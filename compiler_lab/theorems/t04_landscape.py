#!/usr/bin/env python3
"""T04b - why the layout QUBO is friendly and the one-hot QUBO is not.

Same decisions, same variables, same rewards; the ONLY difference is the shape of
the constraint that a solution must satisfy:

  soft  at-most-one:  +P * x_i * x_j            (a block gets <= 1 fall-through)
  hard  exactly-one:  +3P * x_i * x_j - P * x_i (a block gets == 1 fall-through)

`hard` is what you get from the textbook assignment encoding that T03 used for
colours. It is unsatisfiable for the tail block of any layout, so its ground
state must break a rule to be cheap. Three measurements, none of which calls a
solver:

  to_opt_frac   how often a strict single-flip hill climb reaches the best energy
                any arm found (i.e. whether walking downhill is enough)
  illegal_frac  how often that walk stops on a state that is not an answer
  bribe         legal_min_energy - min_energy_found: how much the encoding pays
                you for being infeasible, with legal_min from an exact DP over
                layouts (a proof, not a sample)

Then the annealer is run on both encodings through the identical verification and
repair path, so the claim is checkable end to end.
"""
import sys, os, json, time, argparse, random

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "solvers"))
sys.path.insert(0, HERE)
import qubo_layout as L                                    # noqa: E402
import landscape as LS                                     # noqa: E402
try:
    import verify_layout as V                              # noqa: E402
except Exception:                                          # pragma: no cover
    V = None

THEOREM = "T04b"
TITLE = "Landscape of a fall-through layout QUBO vs an exactly-one layout QUBO"
DEFAULT_OUT = os.path.join(HERE, "..", "findings", "T04_landscape.json")
ENC = {"soft": L.layout_qubo, "hard": L.layout_qubo_onehot}


def x_of_layout(layout, edges):
    """The encoding of a real answer: x_e = 1 iff e is a fall-through."""
    pos = {b: i for i, b in enumerate(layout)}
    out = []
    for (u, v, _f) in edges:
        out.append(1 if pos.get(v, -2) == pos.get(u, -3) + 1 else 0)
    return out


def soft_illegal(x, edges, entry=0):
    out, inc = {}, {}
    for i, (u, v, _f) in enumerate(edges):
        if not x[i]:
            continue
        if v == entry:
            return True
        out[u] = out.get(u, 0) + 1
        inc[v] = inc.get(v, 0) + 1
        if out[u] > 1 or inc[v] > 1:
            return True
    for i, (u, v, _f) in enumerate(edges):
        if x[i]:
            for k, (a, b, _c) in enumerate(edges):
                if k > i and x[k] and a == v and b == u:
                    return True
    return False


def hard_illegal(x, edges):
    """A row is a source block with successors: it must claim exactly one."""
    if soft_illegal(x, edges):
        return True
    rows = {}
    for i, (u, v, _f) in enumerate(edges):
        rows.setdefault(u, []).append(i)
    for u, grp in rows.items():
        if sum(x[i] for i in grp) != 1:
            return True
    return False


def legal_min_energy(edges, n, enc, P, entry=0):
    """Exact best energy among *real answers* (permutations starting at entry).

    Reuses the subset-DP shape but scores each placement with the encoding's own
    bookkeeping: fall-through reward, plus the row term the hard encoding charges.
    Returns (energy, order, proved).
    """
    if n > L.EXACT_CAP:
        return None, None, False
    W = [[0.0] * n for _ in range(n)]
    has_out = [False] * n
    for u, v, f in edges:
        W[u][v] += f
        has_out[u] = True
    size = 1 << n
    dp = [[-1e18] * n for _ in range(size)]
    pr = [[-1] * n for _ in range(size)]
    dp[1 << entry][entry] = 0.0
    for mask in range(size):
        if not (mask >> entry) & 1:
            continue
        row = dp[mask]
        for last in range(n):
            base = row[last]
            if base <= 1e17 * -1:
                continue
            wrow = W[last]
            for nxt in range(n):
                if (mask >> nxt) & 1:
                    continue
                val = base + wrow[nxt]
                if enc == "hard" and has_out[last]:
                    val += P if wrow[nxt] > 0.0 else 0.0
                nm = mask | (1 << nxt)
                if val > dp[nm][nxt]:
                    dp[nm][nxt], pr[nm][nxt] = val, last
    full = size - 1
    best, blast = -1e18, -1
    for last in range(n):
        # no tail correction: the hard encoding drops P *per row* as a constant, and
        # that constant is what pays for an unsatisfied row, whichever row it is. A
        # layout whose tail claims nothing therefore already scores correctly, and
        # charging it again (an earlier revision did `v -= P` here) pushed the DP
        # above the true optimum on 6 of 14 small instances.
        v = dp[full][last]
        if v > best:
            best, blast = v, last
    order, cur, mask = [], blast, full
    while cur != -1:
        order.append(cur)
        prev = pr[mask][cur]
        mask ^= (1 << cur)
        cur = prev
    if len(order) != n:
        return None, None, False
    order.reverse()
    # energy of that layout, read straight off the term list - no re-derivation
    terms, _ = ENC[enc](edges, entry=entry)
    return LS.energy(LS.qubo_dict(terms), x_of_layout(order, edges)), order, True


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--sizes", default="9,11,13,15,17")
    ap.add_argument("--trials", type=int, default=3)
    ap.add_argument("--starts", type=int, default=8)
    ap.add_argument("--budgets", default="200,1500")
    ap.add_argument("--exact-cap", type=int, default=15)
    ap.add_argument("--z3", action="store_true", help="cross-check legal_min with Z3")
    ap.add_argument("--solver", default=None)
    ap.add_argument("--out", default=DEFAULT_OUT)
    a = ap.parse_args()
    L.EXACT_CAP = a.exact_cap
    sizes = [int(x) for x in a.sizes.split(",")]
    budgets = [int(x) for x in a.budgets.split(",")]
    rng = random.Random(20261204)

    rows = []
    for n in sizes:
        for t in range(a.trials):
            E = L.canonical([(u, v, rng.uniform(0.05, 1.0))
                             for u in range(n)
                             for v in range(u + 1, min(n, u + 5)) if rng.random() < 0.45]
                            + [(u, rng.randrange(0, u), rng.uniform(0.1, 0.8))
                               for u in range(2, n) if rng.random() < 0.25])
            if not E:
                continue
            mf = max(f for _u, _v, f in E)
            row = {"instance": f"rand n={n} #{t}", "n": n, "m": len(E),
                   "total_freq": round(L.total_freq(E), 6), "max_freq": round(mf, 6),
                   # Prop A: a conflict pair costs P and gains at most 2*max_f, so
                   # the penalty must dominate or the ground state would lie.
                   "penalty_dominates_conflict": int(L.P_CONFLICT > 2 * mf + 1e-12)}
            ex, exo, prov = L.held_karp(E, n)
            if prov:                              # the two conventions must agree
                row["cost_identity_ok"] = int(abs(L.fall_weight(E, exo) + ex
                                                  - L.total_freq(E)) < 1e-9
                                              and abs(L.layout_cost(E, exo) - ex) < 1e-9)
            row["exact_cost"] = round(ex, 6) if prov else None
            row["exact_proved"] = int(prov)
            if exo:
                row["exact_layout_illegal_soft"] = int(
                    soft_illegal(x_of_layout(exo, E), E))
            per_enc = {}
            for enc in ("soft", "hard"):
                terms, P = ENC[enc](E, entry=0)
                is_il = (lambda x: soft_illegal(x, E)) if enc == "soft" \
                    else (lambda x: hard_illegal(x, E))
                lme, lo, lp = legal_min_energy(E, n, enc, P)
                runs = []
                legal_ens = []
                for ms in budgets:
                    r = L.solve_layout(E, n, solver=a.solver, budget_ms=ms, replicas=8,
                                       seed=101 + n * 3 + t, top_k=8, encoding=ENC[enc],
                                       name=f"T04b-{enc}")
                    x = r.get("best_x") or []
                    lay = r.get("layout") or []
                    le = (LS.energy(LS.qubo_dict(terms), x_of_layout(lay, E))
                          if len(lay) == n else None)
                    if le is not None and r["legal"]:
                        legal_ens.append(le)
                    runs.append({"budget_ms": ms, "layout_energy": None if le is None
                                 else round(le, 6),
                                 "energy": round(r["reported_energy"], 6),
                                 "exact_energy": round(r["exact_energy"], 6),
                                 "mismatch": r["energy_mismatch"],
                                 "shift": r["shift_identity"],
                                 "float32_rounded": r["float32_rounded"],
                                 "rounding_warnings": sum(
                                     1 for w in r["warnings"]
                                     if "round" in w.lower() or "float32" in w.lower()),
                                 "raw_illegal": int(bool(x) and is_il(list(x) + [0] *
                                                                      (len(E) - len(x)))),
                                 "row_violations": (sum(
                                     1 for u, grp in _rows(E).items()
                                     if sum((list(x) + [0] * (len(E) - len(x)))[i]
                                            for i in grp) != 1)
                                     if enc == "hard" and x else None),
                                 "cost_pre": r["cost_pre"], "cost": r["cost"],
                                 "repairs": r["repairs"], "legal": r["legal"],
                                 "runtime_ms": r["runtime_ms"]})
                hc = LS.analyse(terms, min([r["energy"] for r in runs] +
                                           ([LS.energy(LS.qubo_dict(terms),
                                                       x_of_layout(exo, E))] if exo else [])),
                                is_il, starts=a.starts, seed=7 * n + t)
                found = [r["energy"] for r in runs]
                if exo:
                    found.append(LS.energy(LS.qubo_dict(terms), x_of_layout(exo, E)))
                    legal_ens.append(LS.energy(LS.qubo_dict(terms), x_of_layout(exo, E)))
                best_found = min(found)
                per_enc[enc] = {
                    "terms": len(terms), "P": P,
                    "max_coef": round(max(abs(t[2]) for t in terms), 4),
                    "legal_min_energy": round(lme, 6) if lp else None,
                    "legal_min_proved": int(bool(lp)),
                    "best_energy_found": round(best_found, 6),
                    "best_legal_energy": (round(min(legal_ens), 6)
                                          if legal_ens else None),
                    "bribe": round(lme - best_found, 6) if lp else None,
                    "hc": hc, "runs": runs,
                }
            row["enc"] = per_enc
            rows.append(row)
            print(f"  n={n:<3} t={t} m={len(E):<3} exact={row['exact_cost']} "
                  f"soft: bribe={per_enc['soft']['bribe']} "
                  f"to_opt={per_enc['soft']['hc']['to_opt_frac']} "
                  f"illegal={per_enc['soft']['hc']['illegal_frac']} | "
                  f"hard: bribe={per_enc['hard']['bribe']} "
                  f"to_opt={per_enc['hard']['hc']['to_opt_frac']} "
                  f"illegal={per_enc['hard']['hc']['illegal_frac']}", flush=True)

    def agg(enc, path, dflt=0.0):
        vals = []
        for r in rows:
            cur = r["enc"][enc]
            for k in path:
                if isinstance(cur, dict):
                    cur = cur.get(k)
                elif isinstance(cur, (list, tuple)) and isinstance(k, int) \
                        and len(cur) > k:
                    cur = cur[k]
                else:
                    cur = None
                if cur is None:
                    break
            if cur is not None:
                vals.append(cur)
        if not vals:
            return None
        vals = [v for v in vals if v != "inf"]
        return round(sum(vals) / len(vals), 4) if vals else dflt

    summary = {
        "instances": len(rows),
        "proved_legal_min_rows": sum(1 for r in rows
                                     if r["enc"]["soft"]["legal_min_proved"]),
        "bribe_soft_mean": agg("soft", ["bribe"]),
        "bribe_hard_mean": agg("hard", ["bribe"]),
        "bribe_soft_max": max([r["enc"]["soft"]["bribe"] or 0.0 for r in rows] + [0.0]),
        "bribe_hard_max": max([r["enc"]["hard"]["bribe"] or 0.0 for r in rows] + [0.0]),
        "to_opt_soft": agg("soft", ["hc", "to_opt_frac"]),
        "to_opt_hard": agg("hard", ["hc", "to_opt_frac"]),
        "illegal_lo_soft": agg("soft", ["hc", "illegal_frac"]),
        "illegal_lo_hard": agg("hard", ["hc", "illegal_frac"]),
        "unescaped_soft": agg("soft", ["hc", "unescaped"]),
        "unescaped_hard": agg("hard", ["hc", "unescaped"]),
        "escape_overshoot_soft": agg("soft", ["hc", "median_escape_overshoot"]),
        "escape_overshoot_hard": agg("hard", ["hc", "median_escape_overshoot"]),
        "raw_illegal_rate_soft": round(sum(1 for r in rows for x in r["enc"]["soft"]["runs"]
                                           if x["raw_illegal"]) /
                                       max(1, sum(len(r["enc"]["soft"]["runs"]) for r in rows)), 3),
        "raw_illegal_rate_hard": round(sum(1 for r in rows for x in r["enc"]["hard"]["runs"]
                                           if x["raw_illegal"]) /
                                       max(1, sum(len(r["enc"]["hard"]["runs"]) for r in rows)), 3),
        "anneal_cost_soft": agg("soft", ["runs", 0, "cost"]),
        "anneal_cost_hard": agg("hard", ["runs", 0, "cost"]),
        "anneal_cost_soft_1500": agg("soft", ["runs", 1, "cost"]),
        "anneal_cost_hard_1500": agg("hard", ["runs", 1, "cost"]),
        "repair_drop_soft": round(sum(x["cost_pre"] - x["cost"]
                                      for r in rows for x in r["enc"]["soft"]["runs"])
                                  / max(1, sum(len(r["enc"]["soft"]["runs"]) for r in rows)), 6),
        "repair_drop_hard": round(sum(x["cost_pre"] - x["cost"]
                                      for r in rows for x in r["enc"]["hard"]["runs"])
                                  / max(1, sum(len(r["enc"]["hard"]["runs"]) for r in rows)), 6),
        "penalty_dominates_conflict_all": sum(r["penalty_dominates_conflict"]
                                              for r in rows) == len(rows),
        "cost_identity_ok_all": all(r.get("cost_identity_ok", 1) for r in rows),
    }
    invariant = {
        "energy_mismatch_max": max([x["mismatch"] for r in rows for e in ("soft", "hard")
                                    for x in r["enc"][e]["runs"]] + [0.0]),
        "shift_identity_max": max([x["shift"] for r in rows for e in ("soft", "hard")
                                   for x in r["enc"][e]["runs"]] + [0.0]),
        "float32_rounded_total": sum(1 for r in rows for e in ("soft", "hard")
                                     for x in r["enc"][e]["runs"] if x["float32_rounded"]),
        "rounding_warnings_total": sum(x["rounding_warnings"] for r in rows
                                       for e in ("soft", "hard") for x in r["enc"][e]["runs"]),
        "final_illegal_layouts": sum(0 if x["legal"] else 1 for r in rows
                                     for e in ("soft", "hard") for x in r["enc"][e]["runs"]),
        "exact_oracle_rows": sum(1 for r in rows if r["exact_proved"]),
        # energy = -fall = cost - total_freq; the identity is checked in both
        # encodings, so a wrong sign convention anywhere shows up here
        "oracle_mismatches": sum(
            1 for r in rows
            if r["exact_cost"] is not None
            and r["enc"]["soft"]["legal_min_energy"] is not None
            and abs(r["enc"]["soft"]["legal_min_energy"]
                    - (r["exact_cost"] - r["total_freq"])) > 1e-9),
        # direction check the soft-only identity above cannot make: the DP minimum
        # must not exceed the energy of ANY legal layout seen. An earlier revision
        # charged the tail row twice and sat above the true optimum on 6/14 small
        # hard-encoding instances, which inflated every bribe it produced.
        "legal_min_unsound_rows": sum(
            1 for r in rows for e in ("soft", "hard")
            if r["enc"][e]["legal_min_energy"] is not None
            and r["enc"][e]["best_legal_energy"] is not None
            and r["enc"][e]["legal_min_energy"] > r["enc"][e]["best_legal_energy"] + 1e-9),
    }
    doc = {"schema": "compiler_lab/finding/1", "theorem": THEOREM, "title": TITLE,
           "oracle": "exact DP over layouts + solver-free hill climb + qbsolve --json",
           "created": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
           "params": {"sizes": sizes, "trials": a.trials, "starts": a.starts,
                      "budgets": budgets, "exact_cap": L.EXACT_CAP,
                      "quant_grid": L.QUANT, "penalty": L.P_CONFLICT,
                      "solver": L.find_solver(a.solver)},
           "status": "complete", "rows": rows, "summary": summary,
           "invariant": invariant}
    tmp = a.out + ".tmp"
    os.makedirs(os.path.dirname(a.out), exist_ok=True)
    with open(tmp, "w") as fh:
        json.dump(doc, fh, indent=1)
    os.replace(tmp, a.out)
    print("\nSUMMARY")
    for k, v in summary.items():
        print(f"  {k:26} {v}")
    print("INVARIANT")
    for k, v in invariant.items():
        print(f"  {k:26} {v}")


def _rows(E):
    r = {}
    for i, (u, v, _f) in enumerate(E):
        r.setdefault(u, []).append(i)
    return r


if __name__ == "__main__":
    main()
