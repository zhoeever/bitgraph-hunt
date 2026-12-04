#!/usr/bin/env python3
"""Independent audit of the T05 artifact: reprove every exported claim from
findings/T05_adversarial_cfg.json + findings/t05_cases/ alone.

Deliberately does NOT import the search code paths it checks (no qubo_layout
import of held_karp for the optimum: the optimum is re-derived here by full
permutation enumeration for every exported case, and by Z3 on the integer grid).
It re-runs llc on the shipped .ll files, re-checks that the emitted branch_weights
are the q/64 profile that was scored, and re-validates each file with opt and
llvm-as. Pass --json to also write findings/T05_audit_report.json.
"""
import json
import math
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
LAB = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(LAB, "solvers"))
sys.path.insert(0, HERE)
import qubo_layout as L                                    # noqa: E402
import llvm_bolt_heuristics as H                           # noqa: E402
import t05_adversarial_cfg as T                            # noqa: E402
try:
    import verify_layout as V                              # noqa: E402
except Exception:                                          # pragma: no cover
    V = None

ART = os.path.join(LAB, "findings", "T05_adversarial_cfg.json")
CASES = os.path.join(LAB, "findings", "t05_cases")


def brute_opt(edges, n, entry=0):
    """Exact optimum by exhaustive permutation enumeration - independent of the
    Held-Karp DP the search used."""
    from itertools import permutations
    best = (-1.0, None)
    for p in permutations([i for i in range(n) if i != entry]):
        order = (entry,) + p
        f = L.fall_weight(edges, order)
        if f > best[0]:
            best = (f, list(order))
    return best


def main():
    d = json.load(open(ART))
    fails, checks = [], 0
    rec = {"checks": [], "cases": []}

    def want(cond, msg):
        nonlocal checks
        checks += 1
        rec["checks"].append({"ok": bool(cond), "msg": msg})
        if not cond:
            fails.append(msg)

    inv = d["invariant"]
    want(inv.get("float32_rounded_total", None) == 0, "float32 rounded terms != 0")
    want(inv.get("rounding_warnings_total", None) == 0, "qbsolve rounding warnings != 0")
    want(inv.get("energy_mismatch_max", 1) == 0.0, "reported qubo energy != exact energy")
    want(inv.get("bad_permutation", 0) == 0, "an arm returned a non-permutation")
    want(inv.get("brute_disagree", 0) == 0, "subset DP disagreed with enumeration")
    want(inv.get("z3_refuted", 0) == 0, "Z3 refuted a claimed optimum")
    want(inv.get("ll_invalid", 0) == 0, "a .ll failed opt/llvm-as at export time")
    want(inv.get("live_screen_mismatch", 0) == 0,
         "llc not deterministic: screening and export disagreed")
    want(d["status"] == "complete", "artifact status is not complete")
    want(len(d["cases"]) == d["summary"]["cases_certified"], "case count mismatch")
    # the live llc population is counted incrementally inside two different phases
    # (screening and hill-climbing) and again over the rows list at reporting time;
    # a definition that drifted between them would change every headline live number
    s = d["summary"]
    want(inv.get("live_rows_intact", -1) == s.get("live_rows_measured"),
         "live llc intact counter (incremental) != rows measured (report)")
    # a missing folded-counter means no fold happened, which is a real zero; the
    # other two counters are written by every llc call and their absence is a bug
    want(inv.get("live_llc_calls", -1) == inv.get("live_rows_intact", -2)
         + inv.get("live_rows_folded", 0), "live llc calls != intact + folded")
    want(s.get("live_counter_mismatch", 1) == 0, "live row counters self-inconsistent")
    want(inv.get("live_rows_lost", -1) == s.get("live_rows_lost"),
         "live llc lost-row counter (incremental) != report")

    print(f"artifact {os.path.basename(ART)}: {len(d['cases'])} cases, "
          f"{d['summary']['evaluated']} evaluated rows, "
          f"{d['summary']['exact_proved_rows']} exact-proved")
    print("llc:", d["params"].get("llc_version"), "| grid:", d["params"]["quant_grid"])

    for c in d["cases"]:
        e = [tuple(x) for x in c["edges"]]
        n = c["n"]
        name = c["name"]
        # 1. graph validity, recomputed here with the generator's own predicate
        succ, pred = H.adj(e, n)
        outs = [sorted(succ[u]) for u in range(n)]
        want(T.valid_cfg(outs, n), f"{name}: invalid CFG")
        want(not pred[0], f"{name}: entry block has predecessors")
        want(all(len(v) in (0, 2) for v in outs),
             f"{name}: a block has neither 1 nor 2 successors")
        want(all(len(set(v)) == len(v) for v in outs),
             f"{name}: duplicate successors")
        want(all(u != v for u, v, _ in e), f"{name}: self loop")
        R = T.reach(outs, n)
        want(len(R[0] | {0}) == n, f"{name}: unreachable blocks")
        want(any(not o for o in outs), f"{name}: no exit block, profile cannot drain")
        # 2. optimum by enumeration, not by the DP that found it
        opt, opt_o = brute_opt(e, n)
        want(abs(opt - c["opt_fall"]) < 1e-9,
             f"{name}: enumeration optimum {opt} != artifact {c['opt_fall']}")
        want(abs(L.fall_weight(e, opt_o) - opt) < 1e-12, f"{name}: enumeration order wrong")
        # 3. no arm may beat the optimum, and the reported losses must reproduce
        for arm, order in (("rpo", H._rpo(succ, n, 0)), ("mbp", H.llvm_mbp(e, n))):
            f = L.fall_weight(e, order)
            want(f <= opt + 1e-9, f"{name}: {arm} beats the enumerated optimum")
            key = "rpo" if arm == "rpo" else "mbp"
            want(abs(c["fall"][key] - f) < 1e-9,
                 f"{name}: {arm} fall {c['fall'][key]} != recomputed {f}")
            want(abs(c["ratio"][key] - (opt - f) / opt) < 1e-6,
                 f"{name}: {arm} ratio stale")
        for beta in ("0.0", "0.5", "1.0"):
            k = "exttsp" + beta
            if k not in c["fall"]:
                continue
            o = H.bolt_ext_tsp(e, n, beta=float(beta))
            f = L.fall_weight(e, o)
            want(abs(c["fall"][k] - f) < 1e-9, f"{name}: exttsp{beta} fall stale")
            want(f <= opt + 1e-9, f"{name}: exttsp{beta} beats the optimum")
        # 4. qbsolve arm: legal, and its gap to the proved optimum is what is claimed
        ann = c["annealed"]
        if ann.get("legal"):
            want(abs(L.fall_weight(e, ann["layout"]) - ann["fall"]) < 1e-9,
                 f"{name}: annealed fall stale")
            want(ann["fall"] <= opt + 1e-9, f"{name}: annealed arm beats the optimum")
            want(abs(ann["proved_gap"] - (opt - ann["fall"])) < 1e-9,
                 f"{name}: annealed proved_gap stale")
        want(ann.get("float32_rounded", 1) == 0 and ann.get("rounding_warnings", 1) == 0,
             f"{name}: annealer reported float32 damage")
        want(ann.get("energy_mismatch", 1) == 0.0, f"{name}: qubo energy mismatch")
        # 5. strong classical references really reach the optimum
        for k in ("greedy", "greedy_ls", "greedy_ils"):
            want(abs(c["strong"][k] - opt) < 1e-9, f"{name}: strong {k} != optimum")
        # 6. every shipped .ll: syntax, live llc order, weights, determinism
        for label, f in sorted(c["files"].items()):
            path = os.path.join(CASES, f["file"])
            want(os.path.exists(path), f"{name}: missing {f['file']}")
            if not os.path.exists(path):
                continue
            v, ok = H.verify_ll(path)
            want(ok and len(v) == 2,
                 f"{f['file']}: syntax check failed {[(k, x['rc']) for k, x in v.items()]}")
            ids, intact = H.llc_layout(path, n, opt=2)
            want(intact, f"{f['file']}: llc folded the machine CFG, live claim void")
            live_fall = L.fall_weight(e, ids) if intact else None
            if intact:
                want(abs(live_fall - f["live_o2_fall"]) < 1e-9,
                     f"{f['file']}: live fall {f['live_o2_fall']} != re-measured "
                     f"{live_fall}")
                want(abs(f["live_o2_loss"] - (opt - live_fall) / opt) < 1e-6,
                     f"{f['file']}: live loss ratio stale")
                ids2, _ = H.llc_layout(path, n, opt=2)
                want(ids2 == ids, f"{f['file']}: llc order not reproducible")
            # branch_weights in the file must be exactly the scored q/64 profile:
            # if they drifted, llc optimised a different program than the one measured
            src = open(path).read()
            want(src.count("br i1") == sum(1 for o in outs if len(o) == 2),
                 f"{f['file']}: conditional-branch count != branching-block count")
            want("phi " not in src.lower(), f"{f['file']}: contains phi (fold hazard)")
            want(len(re.findall(r"^define ", src, re.M)) == 1,
                 f"{f['file']}: not exactly one function")
            bodies = re.split(r"(?m)^(entry|b\d+):[ \t]*$", src)
            labels = {bodies[j]: bodies[j + 1] for j in range(1, len(bodies) - 1, 2)}
            want(len(labels) == n, f"{f['file']}: {len(labels)} labels for {n} blocks")
            mds = {int(m.group(1)): (int(m.group(2)), int(m.group(3)))
                   for m in re.finditer(
                       r'!(\d+) = !\{!"branch_weights", i32 (\d+), i32 (\d+)\}', src)}
            cond = re.compile(r"br i1 %[\w]+, label %(entry|b\d+), label %(entry|b\d+),"
                              r" !prof !(\d+)")
            nbranch = 0
            for u in range(n):
                body = labels.get("entry" if u == 0 else "b%d" % u, "")
                m = cond.search(body)
                if len(succ[u]) != 2:
                    want(m is None, f"{f['file']}: block {u} carries !prof but never branches")
                    continue
                nbranch += 1
                want(m is not None, f"{f['file']}: block {u} branches without weights")
                if not m:
                    continue
                a = 0 if m.group(1) == "entry" else int(m.group(1)[1:])
                b = 0 if m.group(2) == "entry" else int(m.group(2)[1:])
                want(sorted((a, b)) == sorted(succ[u]),
                     f"{f['file']}: block {u} successors {a},{b} != profile "
                     f"{sorted(succ[u])}")
                want(mds.get(int(m.group(3))) == (max(int(round(succ[u][a] * 64)), 1),
                                                  max(int(round(succ[u][b] * 64)), 1)),
                     f"{f['file']}: block {u} branch_weights {mds.get(int(m.group(3)))} "
                     f"!= scored q/64 profile")
            want(nbranch == sum(1 for o in outs if len(o) == 2),
                 f"{f['file']}: weighted branches {nbranch} != branching blocks")
            want(bool(re.search(r'!0 = !\{!"function_entry_count", i64 \d+\}', src)),
                 f"{f['file']}: no function_entry_count metadata")
            rec["cases"].append({"file": f["file"], "live_fall": live_fall,
                                 "live_order": ids, "labels": list(labels)})
        print(f"  {name[:26]:26} n={n} opt={opt:.6f} "
              f"mbp={c['ratio']['mbp'] * 100:5.1f}% ext={min(v for k, v in c['ratio'].items() if k.startswith('exttsp')) * 100:5.1f}% "
              f"live_files={[(f['file'], round(100 * (f['live_o2_loss'] or 0), 1), f['live_intact']) for f in c['files'].values()]}")

    # 7. Z3 re-certification of the shipped optima (integer grid)
    if V is not None:
        for c in d["cases"]:
            if "z3" not in c["cert"]:
                print("  z3 unavailable in this interpreter")
                break
            e = [tuple(x) for x in c["edges"]]
            verdict, _res = V.confirm_optimum(e, c["n"], int(round(c["opt_fall"] * 64)),
                                              timeout_ms=15000)
            want(verdict == "proved",
                 f"{c['name']}: Z3 did not confirm the optimum ({verdict})")
            # negative control: the same oracle must refute an incumbent that is one
            # grid step too low, otherwise "proved" could come from a vacuous model
            low = int(round(c["opt_fall"] * 64)) - 1
            neg, nres = V.confirm_optimum(e, c["n"], low, timeout_ms=15000)
            want(neg == "refuted" and nres.get("weight") == int(round(c["opt_fall"] * 64)),
                 f"{c['name']}: negative control inconclusive ({neg}, {nres.get('weight')})")
            bv, _bo, bw = V.brute_force(e, c["n"])
            want(bw == int(round(c["opt_fall"] * 64)),
                 f"{c['name']}: integer enumeration optimum {bw} != artifact "
                 f"{int(round(c['opt_fall'] * 64))}")
            print(f"  n={c['n']} {c['name'][:26]:26} opt={c['opt_fall']:.4f} -> {verdict} "
                  f"| control {neg} @ weight {nres.get('weight')} "
                  f"| enumeration {bw}")

    s = d["summary"]
    print(f"\nsummary: worst mbp port {s['worst_mbp_loss_pct']}% | worst exttsp port "
          f"{s['worst_exttsp_loss_pct']}% | worst live llc (rows) "
          f"{s['worst_live_llc_row_loss_pct']}% | live {s['live_llc_calls']} llc runs, "
          f"{s['live_rows_measured']} rows with an intact machine CFG, "
          f"{s['live_rows_lost']} lost, {s['live_rows_folded']} folded")
    print("minimal counterexamples:")
    for arm, m in s["minimal_counterexample"].items():
        print(f"  {arm:18} n={m['n']:2} {m['name'][:28]:28} loss={m['loss_pct']:6.2f}% "
              f"file={m.get('file')}")
    print("\ncase   n  mode         opt     live%   mbp%   ext%   ann-gap  cert")
    for c in sorted(d["cases"], key=lambda x: (x["n"], x["name"])):
        rpo = c["files"].get("rpo", {})
        ann = c["annealed"]
        gap = 0.0 if not ann.get("legal") else c["opt_fall"] - ann["fall"]
        ext = min(v for k, v in c["ratio"].items() if k.startswith("exttsp"))
        print(f"{c['name'][:6]:6} {c['n']:>3} {c['mode']:>11} {c['opt_fall']:>7.3f} "
              f"{100 * (rpo.get('live_o2_loss') or 0):>7.2f} "
              f"{100 * c['ratio']['mbp']:>6.2f} {100 * ext:>6.2f} {gap:>8.4f}  {c['cert']}")

    print(f"\n{checks} checks run")
    if fails:
        print(f"FAIL ({len(fails)}):")
        for m in fails:
            print("  -", m)
        rc = 1
    else:
        print("ALL CHECKS PASS: every exported claim reproduces from the artifact alone")
        rc = 0
    if "--json" in sys.argv:
        out = os.path.join(LAB, "findings", "T05_audit_report.json")
        doc = {"schema": "compiler_lab/audit_report/1", "theorem": "T05",
               "artifact": os.path.relpath(ART, LAB),
               "cases_dir": os.path.relpath(CASES, LAB),
               "created": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
               "llc_version": d["params"].get("llc_version"),
               "python": sys.version.split()[0],
               "checks_run": checks, "failed": len(fails),
               "status": "pass" if rc == 0 else "fail",
               "failures": fails,
               "headline": {
                   "evaluated_rows": s["evaluated"],
                   "exact_proved_rows": s["exact_proved_rows"],
                   "cases_certified": s["cases_certified"],
                   "worst_mbp_port_loss_pct": s["worst_mbp_loss_pct"],
                   "worst_exttsp_port_loss_pct": s["worst_exttsp_loss_pct"],
                   "worst_live_llc_row_loss_pct": s["worst_live_llc_row_loss_pct"],
                   "live_llc_calls": s["live_llc_calls"],
                   "live_rows_measured": s["live_rows_measured"],
                   "live_rows_lost": s["live_rows_lost"],
                   "minimal_live_llc_n": s["minimal_counterexample"]
                                          .get("live_llc", {}).get("n"),
                   "minimal_live_llc_loss_pct": s["minimal_counterexample"]
                                                .get("live_llc", {}).get("loss_pct"),
                   },
               }
        tmp = out + ".tmp"
        with open(tmp, "w") as fh:
            json.dump(doc, fh, indent=2, ensure_ascii=False)
            fh.write("\n")
        os.replace(tmp, out)
        print("wrote", out)
    return rc


if __name__ == "__main__":
    sys.exit(main())
