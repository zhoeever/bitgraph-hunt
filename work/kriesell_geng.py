#!/usr/bin/env python3
"""kriesell_geng.py — исчерпывающая проверка гипотезы 208 (Kriesell) по НЕизоморфным
графам, сгенерированным geng (nauty 2_9_3, собран clang'ом в work/research/nauty2_9_3).

Зачем, если уже есть fi_kriesell_exh (лabeled-перебор):
  labeled-перебор на n вершинах стоит 2^C(n,2) окон — на n=10 это 2^45, нереально.
  geng выдаёт по одному представителю каждого класса изоморфизма, то есть на n=10
  ~5.2 млн граф вместо 3.5e13. Для каждого графа вызывается точный однопроходный
  оракул fi_kriesell (один проход по 2^n, см. work/fast_invariants.c):
      tau(G)=1  <=> num==den>0
      G минимально 1-жёсткий (mt1) <=> tau(G)=1 и ncrit==m (каждое ребро критично)
      контрпример Крисселля <=> mt1 и ndeg2==0 (нет вершин степени 2)
Математическое основание фильтра: 1-жёсткий граф не имеет сочленений (cut vertex),
поэтому -C (двусвязность) — допустимое сужение поиска контрпримера, а не эвристика.

Самодостаточность проверки: --orbit-check пересобирает из unlabeled-набора полный
labeled-образ (размер орбиты = число различных перенумераций) и сверяет суммы с
агрегатами labeled-скана kriesell_exh.py. Так geng и C-оракул проверяют друг друга.

Запуск (только внутри /home/c2412/projects/lean-lab):
  python3 work/kriesell_geng.py --n 9 --min-deg 3
  python3 work/kriesell_geng.py --n 10 --min-deg 3 --biconn --res 0 --mod 4
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
import itertools

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
GENG = os.path.join(HERE, "research", "nauty2_9_3", "geng")


def _bucket(res):
    """Класс tau по (num, den, ...): den==0 — «бесконечность», всё остальное — дробь."""
    num, den = res[0], res[1]
    if den == 0:
        return ">1"
    if num < den:
        return "<1"
    if num == den:
        return "=1"
    return ">1"


def g6_decode(s: str, n: int) -> list[int]:
    """graph6 -> список битовых масок смежности (uint32-семантика)."""
    b = [ord(c) - 63 for c in s]
    assert b[0] == n, f"graph6: заявлено n={n}, в заголовке {b[0]}"
    adj = [0] * n
    k = 1
    bits = 0
    cur = 0
    for i in range(1, n):
        for j in range(i):
            if bits == 0:
                cur = b[k]
                k += 1
                bits = 6
            bits -= 1
            if (cur >> bits) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    assert k == len(b), f"graph6: лишних байт {len(b) - k}"
    return adj


def degrees(adj: list[int], n: int) -> list[int]:
    return [bin(adj[v]).count("1") for v in range(n)]


def orbit_sizes(adj: list[int], n: int) -> int:
    """Число РАЗЛИЧНЫХ перенумераций графа = n!/|Aut|. Только для малых n (грубая сила)."""
    seen = set()
    for p in itertools.permutations(range(n)):
        m = 0
        for i in range(n):
            for j in range(i):
                if (adj[i] >> j) & 1:
                    m |= 1 << (p[i] * n + p[j])
        seen.add(m)
    return len(seen)


def aut_count(adj: list[int], n: int) -> int:
    """|Aut(G)| бэктрекингом по классам степеней. Точно, ничего не знает про C/Lean."""
    deg = [bin(adj[v]).count("1") for v in range(n)]
    # фиксированный порядок обхода: сначала «жёсткие» вершины (мало одинаковых степеней)
    order = sorted(range(n), key=lambda v: (deg[v], -bin(adj[v]).count("1")))
    cand = {v: [u for u in range(n) if deg[u] == deg[v]] for v in range(n)}
    img = [-1] * n
    pre = [-1] * n

    def bt(pos: int, last_cnt: int) -> int:
        if pos == n:
            return 1
        v = order[pos]
        tot = 0
        # соседи среди уже назначенных: их образы обязаны быть соседями образа v
        need = 0
        forb = 0
        for q in range(pos):
            u = order[q]
            if (adj[v] >> u) & 1:
                need |= 1 << img[u]
            else:
                forb |= 1 << img[u]
        used = 0
        for q in range(pos):
            used |= 1 << img[order[q]]
        for u in cand[v]:
            if (used >> u) & 1:
                continue
            if (adj[u] & need) != need:
                continue
            if adj[u] & forb:
                continue
            img[v] = u
            tot += bt(pos + 1, 0)
        img[v] = -1
        return tot

    return bt(0, 0)


def fact(k: int) -> int:
    r = 1
    for i in range(2, k + 1):
        r *= i
    return r


def run_geng(args: list[str]):
    """Поток графов из geng (graph6, без заголовка)."""
    p = subprocess.Popen([GENG] + args, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, text=True, bufsize=1)
    assert p.stdout is not None and p.stderr is not None
    for line in p.stdout:
        line = line.strip()
        if line:
            yield line
    p.stdout.close()
    err = p.stderr.read()
    rc = p.wait()
    if rc != 0:
        raise SystemExit(f"geng rc={rc}: {err.strip()[:400]}")
    if err.strip():
        sys.stderr.write("[geng] " + err.strip()[:400] + "\n")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--min-deg", type=int, default=3,
                    help="нижняя граница минимальной степени (для контрпримера надо 3)")
    ap.add_argument("--biconn", action="store_true",
                    help="только двусвязные (-C): законно, т.к. 1-жёсткий не имеет сочленений")
    ap.add_argument("--max-deg", type=int, default=0, help="-D#, 0 = без ограничения")
    ap.add_argument("--erange", default="", help="mine:maxe для geng, напр. 14:27")
    ap.add_argument("--res", type=int, default=0)
    ap.add_argument("--mod", type=int, default=1)
    ap.add_argument("--limit", type=int, default=0, help="максимум графов (0 = все)")
    ap.add_argument("--ref-sample", type=int, default=0,
                    help="сколько случайных графов сверить с Python-эталоном minimally_tough")
    ap.add_argument("--orbit", action="store_true",
                    help="считать |Aut| и суммы размеров орбит (сверка с labeled-сканом); n<=9")
    ap.add_argument("--expect", default="",
                    help="JSON labeled-скана со строкой {n,min_deg,tau1,mt1} для сверки")
    ap.add_argument("--progress", type=int, default=200000)
    ap.add_argument("--checkpoint", type=int, default=0,
                    help="раз в N графов сбрасывать частичный JSON в --out (защита от обрыва)")
    ap.add_argument("--near-cap", type=int, default=14,
                    help="собирать примеры tau==1 с числом некритичных рёбер <= этого")
    ap.add_argument("--out", default="")
    ap.add_argument("--xcheck", type=int, default=4096,
                    help="каждый N-й граф дополнительно прогнать другим режимом "
                         "(fast/exact) и сверить ncrit и класс tau; 0 = выключить")
    ap.add_argument("--screen", type=int, default=2, choices=(0, 1, 2),
                    help="поли-экран v15 перед дорогим oвалом: 1 = отбрасывать "
                         "графы с lambda>=Delta (теорема v10: у них нет критичных "
                         "рёбер при tau=1); 2 = то же + считать точный lambda для "
                         "всех прошедших экран; 0 = выключить")
    ap.add_argument("--fast", type=int, default=1, choices=(0, 1),
                    help="1 = fi_kriesell_fast (v10): тот же ncrit и то же разбиение "
                         "tau<1/==1/>1, но быстрее; при tau>1 дробь может быть грубее. "
                         "0 = прежний точный проход по всем S")
    a = ap.parse_args()

    if not os.path.exists(GENG):
        raise SystemExit(f"нет geng: {GENG}")
    n = a.n
    if n > 22:
        raise SystemExit("uint32-маски: n<=22")
    # каталог под --out создаём сами: прошлый прогон n=10 отсчитал 5.2M графов и
    # потерял результат на FileNotFoundError в несуществующем work/tmp/geng10b
    if a.out:
        os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)

    import random
    import multi_hunt as M  # нужен Bundle + Python-эталон minimally_tough_ref
    b = M.Bundle()
    if b.multi_version < 7:
        raise SystemExit(f"нужен v7+ (fi_kriesell), а в .so {b.multi_version}")
    if a.ref_sample:
        import fi_reference as REF

    gargs = [("-C" if a.biconn else "-c") + f"d{a.min_deg}"]
    if a.max_deg:
        gargs.append(f"-D{a.max_deg}")
    gargs.append("-q")
    gargs.append(str(n))
    if a.erange:
        gargs.append(a.erange)
    if a.mod > 1:
        gargs.append(f"{a.res}/{a.mod}")

    stat = {
        "n": n, "min_deg": a.min_deg, "biconn": a.biconn, "max_deg": a.max_deg,
        "erange": a.erange, "res": a.res, "mod": a.mod, "geng": " ".join(gargs),
        "graphs": 0, "tau1": 0, "tau_gt1": 0, "tau_lt1": 0, "mt1": 0,
        "violations": 0, "mt1_min_ndeg2": 10 ** 9, "best_cov": -1,
        "best_cov_tau1": -1, "rc_bad": 0, "skipped_over": 0,
        "fast": bool(a.fast), "xcheck": 0, "xcheck_bad": 0,
        "screen": a.screen if b.has_screen else 0,
        "seen": 0, "screened_out": 0, "screen_fail": 0,
        "lam_ge_delta": 0, "lam_eq_2": 0, "lam_hist": {},
    }
    if a.screen and not b.has_screen:
        print("[screen] в .so нет fi_kri_screen (нужна v15) — экран выключен",
              file=sys.stderr, flush=True)
    use_screen = bool(a.screen) and b.has_screen
    mt1: list = []          # [adj, ndeg2, m, ncrit]
    best: list = []         # топ по покрытию критичных рёбер (ЛЮБАЯ τ — см. best_cov_tau1)
    best1: list = []        # топ по покрытию именно среди τ==1 — затравка для kri_climb
    viol: list = []
    nearmiss: list = []     # tau==1 ровно с одним некритичным ребром
    rng = random.Random(12345)
    # (best_cov — метрика «по всем τ»; для τ==1 есть отдельная best_cov_tau1)
    # Отбор для сверки с Python-эталоном — reservoir «k из i», а не шаг от угаданного
    # размера класса: прогон n=12 (delta>=3, Delta<=4) с --ref-sample 80 не проверил
    # НИ ОДНОГО графа, потому что total_guess был завышен на 4 порядка и индекс след.
    # отбора просто не наступил. Reservoir не зависит от знания размера потока.
    ref_budget = 2 * a.ref_sample if a.ref_sample else 0
    ref_checked = ref_t1 = ref_bad = 0
    t0 = time.time()
    seen = 0

    for s in run_geng(gargs):
        adj = g6_decode(s, n)
        d = degrees(adj, n)
        if min(d) < a.min_deg:
            raise SystemExit("geng вернул граф с min degree ниже -d#: проверка не прошла")
        seen += 1
        stat["seen"] += 1
        if use_screen:
            sc = b.kri_screen(n, adj)
            if sc is None:
                stat["screen_fail"] += 1
            elif sc[0] == 0:
                # доказательное отбраковывание: lambda == Delta >= 3 -> ncrit = 0
                stat["screened_out"] += 1
                stat["lam_hist"][str(sc[1])] = stat["lam_hist"].get(str(sc[1]), 0) + 1
                continue
            if a.screen == 2:
                lo = b.lambda_of(n, adj)
                if lo:
                    stat["lam_hist"][str(lo[0])] = stat["lam_hist"].get(str(lo[0]), 0) + 1
                    if lo[0] >= lo[2]:
                        stat["lam_ge_delta"] += 1
                    if lo[0] == 2:
                        stat["lam_eq_2"] += 1
        r = b.kriesell(n, adj, node_limit=1 << 20, fast=bool(a.fast))
        if r is None:
            stat["rc_bad"] += 1
            continue
        num, den, m, ncrit, exact = r
        stat["graphs"] += 1
        if a.xcheck and stat["graphs"] % a.xcheck == 0:
            # контрольный прогон другим режимом: ncrit и класс tau обязаны совпасть
            stat["xcheck"] += 1
            r2 = b.kriesell(n, adj, node_limit=1 << 20, fast=not bool(a.fast))
            if r2 is None or r2[2] != m or r2[3] != ncrit or _bucket(r2) != _bucket(r):
                stat["xcheck_bad"] += 1
                print(f"[xcheck] РАСХОЖДЕНИЕ {s}: {r} vs {r2}", file=sys.stderr, flush=True)
        if den == 0:
            stat["tau_gt1"] += 1
            continue
        if num < den:
            stat["tau_lt1"] += 1
        elif num == den:
            stat["tau1"] += 1
        else:
            stat["tau_gt1"] += 1
        cov = (ncrit * 1000) // m if m else -1
        if cov > stat["best_cov"]:
            stat["best_cov"] = cov
        ndeg2 = sum(1 for x in d if x == 2)
        # насколько граф «почти» минимален: сколько рёбер НЕ критичны
        if num == den > 0:
            miss = m - ncrit
            stat["tau1_min_missing"] = min(stat.get("tau1_min_missing", 10 ** 9), miss)
            # отдельный потолок покрытия ДОЛЬЙ рёбер со свидетелем именно при τ==1:
            # best_cov считается по всем графам (там правят τ>1 с рёбрами-мостами в G-v),
            # поэтому как метрика близости к минимальности он непригоден.
            if cov > stat["best_cov_tau1"]:
                stat["best_cov_tau1"] = cov
            if len(best1) < 40 or cov > best1[-1][0]:
                best1.append((cov, miss, s, list(adj), ndeg2))
                best1.sort(key=lambda x: (-x[0], x[1]))
                del best1[40:]
            if miss < 4:
                stat["tau1_by_missing"] = stat.get("tau1_by_missing", {})
                stat["tau1_by_missing"][str(miss)] = stat["tau1_by_missing"].get(str(miss), 0) + 1
            if miss <= a.near_cap:
                nearmiss.append((miss, m, ncrit, s, ndeg2, list(adj)))
                nearmiss.sort(key=lambda x: (x[0], -x[2]))
                del nearmiss[80:]
        if num == den and den > 0 and ncrit == m:
            stat["mt1"] += 1
            stat["mt1_min_ndeg2"] = min(stat["mt1_min_ndeg2"], ndeg2)
            if len(mt1) < 400:
                mt1.append([adj, ndeg2, m, ncrit])
            if ndeg2 == 0:
                stat["violations"] += 1
                viol.append({"n": n, "adj": adj, "m": m, "graph6": s})
        if len(best) < 20 or cov > best[-1][0]:
            best.append((cov, s, adj, ndeg2))
            best.sort(key=lambda x: -x[0])
            del best[20:]

        # выборка по потоку (reservoir): сверка C-оракула с независимым Python-эталоном
        if a.ref_sample and ref_checked < ref_budget and (
                seen <= a.ref_sample or rng.random() * seen < a.ref_sample):
            ref_checked += 1
            tc = REF.toughness(adj, n)  # Fraction|None, ничего не знает про C
            want = None if den == 0 else (num, den)
            got = None if tc is None else (tc.numerator, tc.denominator)
            if want != got:
                ref_bad += 1
                print(f"[ref] τ РАСХОЖДЕНИЕ graph6={s}: C={num}/{den}, py={tc}", flush=True)
            if num == den > 0:  # минимальность осмысленна только при τ==1
                ref_t1 += 1
                ok = M.minimally_tough_ref(n, adj, REF)
                if bool(ok) != (ncrit == m):
                    ref_bad += 1
                    print(f"[ref] mt1 РАСХОЖДЕНИЕ graph6={s}: C ncrit==m {ncrit == m}, py={ok}",
                          flush=True)

        if a.progress and stat["graphs"] % a.progress == 0:
            el = time.time() - t0
            print(f"  n={n} {stat['graphs']:,} графов (экран выбросил "
                  f"{stat['screened_out']:,} из {seen:,}), tau==1 {stat['tau1']:,}, "
                  f"mt1 {stat['mt1']}, контрпримеров {stat['violations']}, "
                  f"покрытие τ==1 {stat['best_cov_tau1']}‰ (любая τ {stat['best_cov']}‰), "
                  f"min_missing {stat.get('tau1_min_missing','-')}, "
                  f"{stat['graphs']/max(el,1e-9):,.0f}/с", flush=True)
            if a.checkpoint and a.out:
                with open(a.out, "w") as f:
                    json.dump({k: v for k, v in stat.items()
                               if k not in ("mt1_examples", "nearmiss_one_edge")}, f,
                              ensure_ascii=False, indent=1)
        if a.limit and stat["graphs"] >= a.limit:
            stat["skipped_over"] = -1
            break

    stat["mt1_min_ndeg2"] = None if stat["mt1_min_ndeg2"] == 10 ** 9 else stat["mt1_min_ndeg2"]
    stat["seconds"] = round(time.time() - t0, 1)
    stat["ref_checked"] = ref_checked
    stat["ref_bad"] = ref_bad
    stat["mt1_examples"] = mt1
    stat["best_examples"] = [[x[0], x[1], x[2], x[3]] for x in best]
    stat["tau1_best_examples"] = best1
    stat["violations_list"] = viol
    stat["nearmiss_one_edge"] = nearmiss
    if "tau1_min_missing" in stat:
        print(f"[near] tau==1: минимум некритичных рёбер = {stat['tau1_min_missing']}, "
              f"распределение по 0..3 = {stat.get('tau1_by_missing', {})}", flush=True)

    if a.orbit:
        tot_all = tot_t1 = tot_m1 = 0
        f = fact(n)
        for s in run_geng(gargs):
            adj = g6_decode(s, n)
            o = f // aut_count(adj, n)
            tot_all += o
            r = b.kriesell(n, adj, node_limit=1 << 20)
            if r and r[0] == r[1] > 0:
                tot_t1 += o
                if r[2] == r[3]:
                    tot_m1 += o
        stat["orbit_all"] = tot_all
        stat["orbit_tau1"] = tot_t1
        stat["orbit_mt1"] = tot_m1
        print(f"[orbit] n={n}: labeled-аналог всех {tot_all:,}, tau==1 {tot_t1:,}, mt1 {tot_m1:,}",
              flush=True)
        if a.expect:
            reg = json.load(open(a.expect))
            rows = reg["results"] if isinstance(reg, dict) and "results" in reg else reg
            want = next((x for x in rows if int(x.get("n", -1)) == n
                         and int(x.get("min_deg", -1)) == a.min_deg), None)
            if want is None:
                print(f"[orbit] в {a.expect} нет строки n={n} min_deg={a.min_deg}")
            else:
                for key, got in (("tau1", tot_t1), ("mt1", tot_m1)):
                    exp = want.get(key)
                    mark = "СОВПАЛО" if exp == got else "РАСХОЖДЕНИЕ"
                    print(f"[orbit] {key}: geng {got:,} vs labeled {exp:,} -> {mark}")
                stat["orbit_expect"] = want

    print(json.dumps({k: v for k, v in stat.items()
                      if k not in ("mt1_examples", "best_examples", "violations_list",
                                   "nearmiss_one_edge", "orbit_expect",
                                   "tau1_best_examples")},
                     ensure_ascii=False, indent=1))
    if stat["violations"]:
        print("!!! КОНТРПРИМЕР НАЙДЕН !!!", flush=True)
        for v in viol:
            print("  graph6:", v["graph6"], "adj:", [hex(x) for x in v["adj"]])
    if a.out:
        with open(a.out, "w") as f:
            json.dump(stat, f, ensure_ascii=False, indent=1)
        print("[out]", a.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
