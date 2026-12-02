#!/usr/bin/env python3
"""work/kriesell_exh.py — исчерпывающая (доказательная) проверка Kriesell 208.

Гипотеза Кризеля: всякий минимально 1-жёсткий граф имеет вершину степени 2.
Случайный поиск по ней бесплоден: tau==1 встречается сплошь и рядом, а
минимальная 1-жёсткость — почти никогда (см. work/tmp/kriesell_targeted.log:
~700k графов C_n+хорды с tau==1 дают ноль минимальных). Поэтому для малых n
перебираем ВСЕ графы на n вершинах помеченным перебором масок рёбер и получаем
доказательную границу, а не вероятностную.

Движок — fi_kriesell_exh (v8) в work/fast_invariants.so: отсев по числу рёбер и
степеням, затем DP по компонентам за O(2^n) с ранним выходом, затем Тарьян только
по witness-маскам. Здесь только распараллеливание по диапазонам масок и сверка.

Запуск:
  python3 work/kriesell_exh.py --validate                # сверка движка n<=6
  python3 work/kriesell_exh.py --n 7 --workers 7         # перебор n<=7
  python3 work/kriesell_exh.py --n 8 --workers 7         # перебор n=8 (часы)
"""
import argparse
import ctypes
import json
import os
import sys
import time
from multiprocessing import Pool

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "work"))
SO = os.path.join(ROOT, "work", "fast_invariants.so")
EXH_MAX_N = 11

_W = {}  # пер-процессный кэш загрузки


def lib():
    key = os.getpid()
    if key not in _W:
        L = ctypes.CDLL(SO)
        L.fi_kriesell_exh.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64,
            ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_int), ctypes.c_int,
            ctypes.POINTER(ctypes.c_int64), ctypes.POINTER(ctypes.c_int64),
            ctypes.c_int, ctypes.c_int,
        ]
        L.fi_kriesell_exh.restype = ctypes.c_int64
        _W[key] = L
    return _W[key]


def edges(n):
    return [(u, v) for u in range(n) for v in range(u + 1, n)]


def exh_scan(n, lo, hi, min_deg, cap=200000, budget=0, emin=0, emax=0):
    """Один проход по маскам [lo,hi). Возвращает (stat, results, pos, written_truncated)."""
    L = lib()
    out = (ctypes.c_uint32 * (cap * n))()
    omask = (ctypes.c_int64 * cap)()
    ond = (ctypes.c_int * cap)()
    stat = (ctypes.c_int64 * 6)()
    pos = ctypes.c_int64(lo)
    rc = L.fi_kriesell_exh(n, min_deg, lo, hi, budget, out, omask, ond, cap,
                           ctypes.byref(pos), stat, emin, emax)
    if rc < 0:
        raise RuntimeError(f"fi_kriesell_exh rc={rc} (n={n} min_deg={min_deg})")
    res = []
    for k in range(int(rc)):
        adj = [int(out[k * n + v]) for v in range(n)]
        res.append((int(omask[k]), int(ond[k]), adj))
    return ([int(x) for x in stat], res, int(pos.value), rc >= cap)


def shard(task):
    n, lo, hi, min_deg, emin, emax = task
    t0 = time.time()
    stat, res, pos, trunc = exh_scan(n, lo, hi, min_deg, emin=emin, emax=emax)
    # на диск — счётчики + ВСЕ нарушения (ndeg2=0) + примеры mt1. Примеры нужны не
    # только «поглядеть»: по ним считается разбивка цикл/не-цикл, поэтому обрезать их
    # до 8 строк нельзя — на n<=8 это ломало полный учёт (22 680 mt1 давали 98+638).
    cap_rows = 30000 if n <= 8 else 400
    seen, keep = set(), []
    for r in res:
        if r[0] in seen:
            continue
        seen.add(r[0])
        if r[1] == 0 or len(keep) < cap_rows:
            keep.append(r)
    return (n, min_deg, lo, hi, stat, keep, time.time() - t0, trunc, emin, emax)


def is_cycle(n, adj):
    m = sum(bin(a).count("1") for a in adj) // 2
    return m == n and all(bin(adj[v]).count("1") == 2 for v in range(n))


def validate(max_n=6, min_deg=2):
    """Движок перебора против НЕЗАВИСИМОГО однографового оракула fi_kriesell
    и против честного Python-эталона minimally_tough (перебор удалений рёбер)."""
    import multi_hunt as M
    bd = M.Bundle(node_limit=8_000_000)
    assert bd.multi_version >= 8, f"нужна .so v8, есть {bd.multi_version}"
    bad_c = bad_r = tot = nmt = 0
    t0 = time.time()
    for n in range(3, max_n + 1):
        total = 1 << len(edges(n))
        stat, res, pos, trunc = exh_scan(n, 0, total, min_deg)
        if trunc:
            print(f"  [warn] n={n}: буфер результатов переполнен, сравнение неполное")
        got = {mk for mk, _nd, _a in res}
        # независимый пересчёт по маскам через fi_kriesell
        ref, ref_h = {}, {}
        E = edges(n)
        for mk in range(total):
            bits = bin(mk).count("1")
            if bits < (n * min_deg + 1) // 2:
                continue
            adj = [0] * n
            for k, (u, v) in enumerate(E):
                if (mk >> k) & 1:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            if any(bin(adj[v]).count("1") < min_deg for v in range(n)):
                continue
            inv = bd(n, adj, M.FL["BASIC"])
            if inv["conn"] != 1:
                continue
            k = bd.kriesell(n, adj)
            if k is None:
                continue
            ref[mk] = (k[0] == k[1] and k[1] > 0 and k[2] > 0 and k[3] == k[2])
            if not ref[mk]:
                continue
            h = M.minimally_tough(bd, n, adj, 1, 1)
            if h is not None:
                ref_h[mk] = h
        tot += len(ref)
        nmt += sum(1 for x in ref.values() if x)
        d1 = {mk for mk, v in ref.items() if v}
        if d1 != got:
            bad_c += 1
            print(f"  [FAIL] n={n}: exh vs fi_kriesell: только_exh="
                  f"{sorted(got - d1)[:3]} только_kriesell={sorted(d1 - got)[:3]}")
        d2 = {mk for mk, v in ref_h.items() if v}
        if d2 != (got & set(ref_h)):
            bad_r += 1
            print(f"  [FAIL] n={n}: exh vs minimally_tough: "
                  f"{sorted(d2 ^ (got & set(ref_h)))[:3]}")
        print(f"  n={n}: масок {total}, в воротах {len(ref)}, mt1(exh) {len(got)}, "
              f"mt1(fi_kriesell) {len(d1)}, сверено с Python-эталоном {len(ref_h)}")
    print(f"СВЕРКА: графов {tot}, минимально 1-жёстких {nmt}, "
          f"расхождений с fi_kriesell {bad_c}, с Python-эталоном {bad_r} "
          f"({time.time()-t0:.0f} c)")
    return bad_c + bad_r


def load_state(state_path, n, min_deg, emin, emax):
    """Завершённые шары: {(lo,hi): stat}. Позволяет продолжить часовой перебор
    после обрыва — на этой машине 11 ч однопоточного огня лучше не терять."""
    done = {}
    if not os.path.exists(state_path):
        return done
    with open(state_path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                d = json.loads(line)
            except Exception:
                continue
            if d.get("n") != n or d.get("min_deg") != min_deg:
                continue
            if int(d.get("emin", 0)) != emin or int(d.get("emax", 0)) != emax:
                continue
            done[(int(d["lo"]), int(d["hi"]))] = d
    return done


def run_n(n, min_deg, workers, shards_per_worker=16, quiet=False,
          state_path=None, emin=0, emax=0):
    total = 1 << len(edges(n))
    per = max(1, total // (workers * shards_per_worker))
    all_tasks, lo = [], 0
    while lo < total:
        all_tasks.append((n, lo, min(lo + per, total), min_deg, emin, emax))
        lo += per
    done = load_state(state_path, n, min_deg, emin, emax) if state_path else {}
    tasks = [t for t in all_tasks if (t[1], t[2]) not in done]
    agg = [0] * 6
    res = []
    for d in done.values():
        for j in range(5):          # stat[5] — это ЛУЧШЕЕ покрытие, не сумма
            agg[j] += d["stat"][j]
        agg[5] = max(agg[5], d["stat"][5])
        res.extend(tuple(x) for x in d.get("res", []))
    if done and not quiet:
        print(f"  n={n} min_deg={min_deg}: продолжено с {len(done)} готовых шаров, "
              f"осталось {len(tasks)}", flush=True)
    t0 = time.time()
    seen = len(done)
    if tasks:
        outf = open(state_path, "a") if state_path else None
        if outf:
            try:
                os.chmod(state_path, 0o644)
            except OSError:
                pass
        with Pool(workers) as pool:
            try:
                for (nn, md, lo, hi, stat, rr, dt,
                     trunc, en, ex) in pool.imap_unordered(shard, tasks, chunksize=1):
                    for j in range(5):
                        agg[j] += stat[j]
                    agg[5] = max(agg[5], stat[5])
                    res.extend(rr)
                    seen += 1
                    if trunc and not quiet:
                        print(f"  [warn] шар {lo:#x}: >capacity, счётчики верны, "
                              f"примеры усечены", flush=True)
                    if outf:
                        outf.write(json.dumps({"n": nn, "min_deg": md, "lo": lo,
                                              "hi": hi, "stat": stat, "res": rr,
                                              "emin": en, "emax": ex},
                                             ensure_ascii=False) + "\n")
                        outf.flush()
                    if not quiet and (seen % max(1, len(all_tasks) // 20) == 0
                                      or seen == len(all_tasks)):
                        el = time.time() - t0
                        new_masks = agg[0] - sum(d["stat"][0] for d in done.values())
                        rate = max(new_masks, 1) / max(el, 1e-9)
                        left = (sum(t[2] - t[1] for t in tasks[seen - len(done):])
                                if seen > len(done) else 0)
                        print(f"  n={n} {seen}/{len(all_tasks)} шаров, масок {agg[0]:,} "
                              f"({rate:,.0f}/с с учётом {workers} процессов), "
                              f"степени {agg[1]:,}, tau==1 {agg[2]:,}, mt1 {agg[3]:,}, "
                              f"контрпримеров {agg[4]:,}, осталось {left:,} масок "
                              f"~{left/max(rate,1e-9)/60:.0f} мин", flush=True)
            finally:
                if outf:
                    outf.close()
    el = time.time() - t0
    cyc = sum(1 for _mk, _nd, a in res if is_cycle(n, a))
    noncyc = [(mk, nd, a) for mk, nd, a in res if not is_cycle(n, a)]
    return {
        "n": n, "min_deg": min_deg, "total_masks": total,
        "emin": emin, "emax": emax,
        "enumerated": agg[0], "deg_pass": agg[1], "tau1": agg[2],
        "mt1": agg[3], "violations": agg[4], "best_crit_pct": agg[5],
        "mt1_cycles": cyc, "mt1_non_cycles": len(noncyc),
        "min_ndeg2": min((nd for _m, nd, _a in res), default=None),
        "seconds": round(el, 1),
        "examples_noncycle": [
            {"mask": mk, "ndeg2": nd, "adj": a} for mk, nd, a in noncyc[:12]],
        "examples_cycle": [
            {"mask": mk, "ndeg2": nd, "adj": a} for mk, nd, a in res[:4]],
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=7)
    ap.add_argument("--nlist", default="", help="через запятую, перекрывает --n")
    ap.add_argument("--min-deg", dest="min_deg", type=int, default=2,
                    help="2 = весь census; 3 = только потенциальные контрпримеры")
    ap.add_argument("--workers", type=int, default=7)
    ap.add_argument("--shards", type=int, default=16,
                    help="шаров на процесс: крупнее = чекпойнт реже")
    ap.add_argument("--validate", action="store_true")
    ap.add_argument("--max-validate-n", type=int, default=6)
    ap.add_argument("--out", default=os.path.join(ROOT, "work", "findings",
                                                  "kriesell_exh.json"))
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--emin", type=int, default=0,
                    help="минимум рёбер в полосе перебора (0 = авто от min-deg)")
    ap.add_argument("--emax", type=int, default=0,
                    help="максимум рёбер в полосе (0 = все)")
    ap.add_argument("--state", default="",
                    help="JSONL чекпойнт шаров (по умолчанию <out>.state.jsonl)")
    a = ap.parse_args()

    if a.validate:
        rc = validate(min(6, a.max_validate_n), a.min_deg)
        sys.exit(1 if rc else 0)

    ns = [int(x) for x in a.nlist.split(",") if x.strip()] or [a.n]
    state = a.state or (a.out + ".state.jsonl")
    out = []
    for n in ns:
        if n > EXH_MAX_N:
            print(f"n={n} > {EXH_MAX_N} — движок перебора не рассчитан, пропуск")
            continue
        r = run_n(n, a.min_deg, a.workers, a.shards, quiet=a.quiet,
                  state_path=state, emin=a.emin, emax=a.emax)
        out.append(r)
        v = r["violations"]
        print(f"[kri] n={n}: перебрано {r['enumerated']:,} масок, прошли степени "
              f"{r['deg_pass']:,}, tau==1 {r['tau1']:,}, минимально 1-жёстких "
              f"{r['mt1']:,} (циклов {r['mt1_cycles']}, не-циклов "
              f"{r['mt1_non_cycles']}), КОНТРПРИМЕРОВ: {v}, "
              f"мин. ndeg2 у mt1: {r['min_ndeg2']}, время {r['seconds']} c",
              flush=True)
        if v:
            print("### НАРУШЕНИЕ КРИЗЕЛЯ НАЙДЕНО ###")
    old = []
    if os.path.exists(a.out):
        try:
            with open(a.out) as f:
                old = json.load(f)
        except Exception:
            old = []
        old = [x for x in old if (x.get("n"), x.get("min_deg"))
               not in {(y["n"], y["min_deg"]) for y in out}]
    with open(a.out, "w") as f:
        json.dump(old + out, f, ensure_ascii=False, indent=1)
    print(f"[kri] записано -> {a.out}")


if __name__ == "__main__":
    main()
