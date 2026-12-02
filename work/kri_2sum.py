#!/usr/bin/env python3
"""kri_2sum.py — охота за кубическим контрпримером через 2-рёберные разрезы.

ОСНОВАНИЕ (теорема v10 + лемма L1 + 2-связность):
  кубический контрпример Криселлу (delta=3, минимально 1-упорядоченный) обязан
  иметь lambda(G) < Delta(G) = 3; мостов быть не может (1-упорядоченный граф
  2-связен), значит lambda(G) = 2 РОВНО. Любой 2-рёберный разрез кубического
  графа даёт РОВНО ДВЕ части (три части означали бы мост), и распределение двух
  висячих концов по частям бывает только двух типов:
    (2+2) обе части — «2-полюсы»: ровно две вершины степени 2, остальные 3;
    (1+2) одна вершина несёт ОБА конца — «1-полюс»: одна вершина степени 1,
         остальные 3; склеивается с 2-полюсом рёбрами v-p и v-q.
  Оба матча склейки (прямой и крест-накрест) различны, если у полюса нет
  автоморфизма, меняющего порты; для самоклейки это тоже верно — см. ниже.
  Поэтому КУБИЧЕСКИЙ СЛУЧАЙ КРИСЕЛЛА ПЕРЕБИРАЕТСЯ ПОЛНО КОНСТРУКЦИЕЙ, а не
  geng-ом по всем кубическим графам (n=20: 22.8M против ~100k здесь).
  Отсюда: КУБИЧЕСКИЙ СЛУЧАЙ КРИСЕЛЛА ПЕРЕБИРАЕТСЯ ПОЛНО КОНСТРУКЦИЕЙ, а не
  geng-ом по всем кубическим графам (n=20: 22.8M против ~100k здесь).

Работа:
  --pieces NMAX   собрать пул 2-полюсов sizes <= NMAX (кэш work/tmp/poles/)
  --total N       склеить все пары (оба матча портов), канонизировать labelg-ом,
                  прогнать oвал v10 -> mt1 / контрпримеры / лучшее покрытие
  --verify N      полнота: каждый кубический граф с lambda=2 из geng обязан
                  встретиться среди склеек (сверка канонических форм)
  --sample K N    вместо полного перебора пар — K случайных склеек (для больших N)

Запуск:  python3 work/kri_2sum.py --pieces 16 --total 20 [--out work/tmp/...]
"""
from __future__ import annotations

import argparse
import json
import itertools
import os
import random
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kriesell_geng as KG  # noqa: E402
import multi_hunt as M  # noqa: E402

NAUTY = os.path.join(HERE, "research", "nauty2_9_3")
LABELG = os.path.join(NAUTY, "labelg")
POLE_DIR = os.path.join(HERE, "tmp", "poles")


def degs(a, n):
    return [bin(a[i]).count("1") for i in range(n)]


def g6_encode(adj, n):
    """adj -> graph6 (одиночный байт заголовка, n<=62)."""
    bits = []
    for v in range(1, n):            # graph6: нижний треугольник по строкам, v ВОСХОДЯЩЕЙ
        for u in range(v):
            bits.append((adj[u] >> v) & 1)
    while len(bits) % 6:
        bits.append(0)
    out = [chr(63 + n)]
    for i in range(0, len(bits), 6):
        x = 0
        for b in bits[i:i + 6]:
            x = (x << 1) | b
        out.append(chr(63 + x))
    return "".join(out)


def canonical(lines):
    """Канонические формы graph6 пачкой через labelg (порядок сохраняется)."""
    if not lines:
        return []
    p = subprocess.run([LABELG, "-q"], stdout=subprocess.PIPE,
                       stderr=subprocess.DEVNULL, text=True,
                       input="".join(s + "\n" for s in lines))
    got = [x.strip() for x in p.stdout.splitlines() if x.strip()]
    if len(got) != len(lines):
        raise SystemExit(f"labelg вернул {len(got)} строк на {len(lines)} входа "
                         f"(rc={p.returncode})")
    return got


def load_upoles(nmax, verbose=True):
    """{n: [(adj, v)]} — «1-полюсы»: ровно одна вершина степени 1, остальные 3.

    Это второй тип кусков 2-рёберного разреза: оба разрезаемых ребра инцидентны
    ОДНОЙ вершине kуска. Тогда внутри куска у неё степень 1, у всех прочих 3;
    сумма степеней 3n-2 чётна => n чётно. Склеивается с обычным 2-полюсом
    добавлением рёбер v-p и v-q (оба конца в разных частях, параллельных рёбер
    не возникает). Без этих кусков конструкция принципиально неполна: существует
    кубический двусвязный граф с lambda=2, единственный 2-разрез которого даёт
    части типа (1-полюс, 2-полюс)."""
    os.makedirs(POLE_DIR, exist_ok=True)
    pool = {}
    for n in range(6, nmax + 1, 2):
        cache = os.path.join(POLE_DIR, f"upole{n}.txt")
        if os.path.exists(cache):
            rows = []
            for line in open(cache):
                f = line.split()
                if not f:
                    continue
                s = f[0]
                a = KG.g6_decode(s, n)
                if g6_encode(a, n) != s:
                    raise SystemExit(f"битый кэш {cache}: {s}")
                rows.append((a, int(f[1])))
            pool[n] = rows
            if verbose:
                print(f"  1-полюс n={n}: {len(rows)} (кэш)", flush=True)
            continue
        rows = []
        for s in KG.run_geng(["-q", "-c", "-d1", "-D3", str(n)]):
            nn = ord(s[0]) - 63
            a = KG.g6_decode(s, nn)
            d = degs(a, nn)
            one = [i for i, x in enumerate(d) if x == 1]
            if len(one) != 1 or any(x not in (1, 3) for x in d):
                continue
            e = g6_encode(a, nn)
            if KG.g6_decode(e, nn) != a:
                raise SystemExit(f"g6_encode/decode разъехался на {s} (n={nn})")
            rows.append((a, one[0]))
        with open(cache, "w") as f:
            for a, v in rows:
                f.write("%s %d\n" % (g6_encode(a, nn), v))
        pool[n] = rows
        if verbose:
            print(f"  1-полюс n={n}: {len(rows)}", flush=True)
    return pool


def load_pieces(nmax, verbose=True):
    """{n: [(adj, (p,q))]} — кубические 2-полюсы на n вершинах, только чётные n."""
    os.makedirs(POLE_DIR, exist_ok=True)
    pool = {}
    for n in range(4, nmax + 1, 2):
        cache = os.path.join(POLE_DIR, f"pole{n}.txt")
        if os.path.exists(cache):
            rows = []
            for line in open(cache):
                f = line.split()
                if not f:
                    continue
                s = f[0]
                a = KG.g6_decode(s, n)
                if g6_encode(a, n) != s:
                    raise SystemExit(f"битый кэш {cache}: {s} декодируется в другую грань")
                rows.append((a, (int(f[1]), int(f[2]))))
            pool[n] = rows
            if verbose:
                print(f"  pole n={n}: {len(rows)} (кэш)", flush=True)
            continue
        rows = []
        for s in KG.run_geng(["-q", "-c", "-d2", "-D3", str(n)]):
            nn = ord(s[0]) - 63
            a = KG.g6_decode(s, nn)
            d = degs(a, nn)
            ports = [i for i, x in enumerate(d) if x == 2]
            if len(ports) != 2 or any(x not in (2, 3) for x in d):
                continue
            e = g6_encode(a, nn)
            if KG.g6_decode(e, nn) != a:      # страховка: кодирование обязано быть обратимым
                raise SystemExit(f"g6_encode/decode разъехался на {s} (n={nn})")
            rows.append((a, tuple(ports)))
        with open(cache, "w") as f:
            for a, (p, q) in rows:
                f.write("%s %d %d\n" % (g6_encode(a, nn), p, q))
        pool[n] = rows
        if verbose:
            print(f"  pole n={n}: {len(rows)}", flush=True)
    return pool


def glue(A, pA, qA, B, pB, qB, nA, nB, match):
    """Склейка двух 2-полюсов; match=0: pA-pB, qA-qB; match=1: крестом."""
    n = nA + nB
    adj = [0] * n
    for i in range(nA):
        adj[i] = A[i]
    for j in range(nB):
        x = 0
        for v in range(nB):
            if (B[j] >> v) & 1:
                x |= 1 << (nA + v)
        adj[nA + j] = x
    b1, b2 = (pB, qB) if match == 0 else (qB, pB)
    adj[pA] |= 1 << (nA + b1)
    adj[nA + b1] |= 1 << pA
    adj[qA] |= 1 << (nA + b2)
    adj[nA + b2] |= 1 << qA
    return adj


def pair_list(pool, total, splits=None):
    out = []
    for nA in sorted(pool):
        nB = total - nA
        if nB not in pool or nB < nA:
            continue
        if splits and (nA, nB) not in splits:
            continue
        out.append((nA, nB))
    return out


def glue12(A, v, B, pB, qB, nA, nB):
    """Склейка 1-полюса A (порт v) с 2-полюсом B: рёбра v-pB и v-qB."""
    n = nA + nB
    adj = [0] * n
    for i in range(nA):
        adj[i] = A[i]
    for j in range(nB):
        x = 0
        for w in range(nB):
            if (B[j] >> w) & 1:
                x |= 1 << (nA + w)
        adj[nA + j] = x
    adj[v] |= 1 << (nA + pB)
    adj[nA + pB] |= 1 << v
    adj[v] |= 1 << (nA + qB)
    adj[nA + qB] |= 1 << v
    return adj


def enumerate_glue(pool, pool1, total, splits=None):
    """генератор (g6, kind, nA, nB) по всем склейкам: 2+2 (оба матча, включая
    самоклеечные крест-накрест) и 1+2."""
    def ok(nA, nB):
        return not splits or (nA, nB) in splits
    for nA in sorted(pool):
        nB = total - nA
        if nB not in pool or nB < nA or not ok(nA, nB):
            continue
        LA = pool[nA]
        LB = pool[nB]
        if nA == nB:
            for i in range(len(LA)):
                for j in range(i, len(LA)):
                    a, (p, q) = LA[i]
                    b, (r, s) = LA[j]
                    # ВАЖНО: при i == j оба матча РАЗНЫЕ графы, если у полюса нет
                    # автоморфизма, меняющего порты местами. Раньше крест-матч для
                    # i == j пропускался («то же самое») — именно так терялись
                    # «не склеивающиеся» графы на n=16.
                    for m in (0, 1):
                        yield g6_encode(glue(a, p, q, b, r, s, nA, nB, m),
                                        nA + nB), "2+2", nA, nB
        else:
            for a, (p, q) in LA:
                for b, (r, s) in LB:
                    for m in (0, 1):
                        yield g6_encode(glue(a, p, q, b, r, s, nA, nB, m),
                                        nA + nB), "2+2", nA, nB
    if pool1:
        for nA in sorted(pool1):
            nB = total - nA
            if nB not in pool or not ok(min(nA, nB), max(nA, nB)):
                continue
            for a, v in pool1[nA]:
                for b, (p, q) in pool[nB]:
                    yield g6_encode(glue12(a, v, b, p, q, nA, nB),
                                    nA + nB), "1+2", nA, nB


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--pieces", type=int, default=12)
    ap.add_argument("--total", type=int, default=0)
    ap.add_argument("--verify", type=int, default=0)
    ap.add_argument("--sample", type=int, default=0)
    ap.add_argument("--split", default="", help="напр. 8+12,10+10")
    ap.add_argument("--out", default="")
    ap.add_argument("--progress", type=int, default=2000)
    ap.add_argument("--checkpoint", type=int, default=0)
    ap.add_argument("--rebuild", action="store_true")
    a = ap.parse_args()

    ntot0 = a.total or a.verify or 0
    # для ПОЛНОТЫ нужно покрыть и перекосные сплиты 4 + (N-4), а не только половинки
    nmax = max(a.pieces, ntot0 - 4, 8)
    t0 = time.time()
    pool = load_pieces(nmax)
    pool1 = load_upoles(nmax)
    print("2-полюсы за %.1fs: %s" % (time.time() - t0,
          {k: len(v) for k, v in pool.items()}), flush=True)
    print("1-полюсы: %s" % ({k: len(v) for k, v in pool1.items()}), flush=True)

    splits = None
    if a.split:
        splits = set()
        for part in a.split.split(","):
            x, y = part.split("+")
            splits.add((int(x), int(y)))

    b = M.Bundle()
    print("библиотека v%d" % b.multi_version, flush=True)
    ntot = a.total or a.verify
    if not ntot:
        return 0

    # ---- сбор канонических склеек (кэш: канонические формы по total) ----------
    cache = os.path.join(HERE, "tmp", "2sum", f"n{ntot}.txt")
    if not a.sample and os.path.exists(cache) and not a.rebuild:
        raw = [x.strip() for x in open(cache) if x.strip()]
        print("склеи загружены из кэша %s: %d" % (cache, len(raw)), flush=True)
    else:
        raw = []
    t0 = time.time()
    kinds = {}
    seen_pairs = len(raw)
    if raw and not a.sample:
        pass
    elif a.sample:
        allp = list(enumerate_glue(pool, pool1, ntot, splits))
        rnd = random.Random(777)
        pick = [g for g, *_ in rnd.sample(allp, min(a.sample, len(allp)))]
        raw = canonical(pick)
        print("случайная выборка %d из %d склеек" % (len(pick), len(allp)), flush=True)
    else:
        buf = []
        seen_pairs = 0
        kinds = {}
        for g, kind, nA, nB in enumerate_glue(pool, pool1, ntot, splits):
            buf.append(g)
            kinds[kind] = kinds.get(kind, 0) + 1
            seen_pairs += 1
            if len(buf) >= 200000:
                raw.extend(canonical(buf))
                buf = []
                print("  ... склеек %d, канонизировано %.0fs" % (seen_pairs,
                      time.time() - t0), flush=True)
        if buf:
            raw.extend(canonical(buf))
        print("склеек всего %d %s, канонизация %.0fs"
              % (seen_pairs, kinds, time.time() - t0), flush=True)
        uniq = sorted(set(raw))
        print("РАЗЛИЧНЫХ (по labelg): %d из %d" % (len(uniq), len(raw)), flush=True)
        os.makedirs(os.path.dirname(cache), exist_ok=True)
        with open(cache, "w") as f:
            f.write("\n".join(raw) + "\n")
        print("[cache]", cache, flush=True)

    if a.verify:
        canon_set = set(raw)
        if not canon_set:
            raise SystemExit("--verify требует заранее собранного множества склеек")
        miss = []
        k = lam2 = 0
        t1 = time.time()
        buf = []
        rows = []
        for s in KG.run_geng(["-q", "-C", "-d3", "-D3", str(a.verify)]):
            nn = ord(s[0]) - 63
            adj = KG.g6_decode(s, nn)
            sc = b.kri_screen(nn, adj)
            if sc and sc[0] == 0:
                continue          # lambda=3: теорема уже исключила
            buf.append(s)
            rows.append(nn)
            k += 1
        if buf:
            for c in canonical(buf):
                if c not in canon_set:
                    miss.append(c)
        lam2 = len(buf)
        print("[verify] n=%d: кубических с lambda<=2 из geng: %d; внеconstructа: %d"
              % (a.verify, lam2, len(miss)), flush=True)
        for c in miss[:5]:
            print("   !! не склеивается: %s" % c, flush=True)
        if miss:
            return 1
        print("[verify] КОНСТРУКЦИЯ ПОЛНА: каждый lambda=2 кубический граф n=%d "
              "получен склейкой (2-полюсы + 1-полюсы) (%.0fs)"
              % (a.verify, time.time() - t1), flush=True)
        res = {"verify": a.verify, "class_size_lambda2": lam2, "outside": len(miss),
               "verify_ok": not miss, "glued_raw": seen_pairs,
               "glue_kinds": kinds, "distinct": len(set(raw)),
               "seconds": round(time.time() - t1, 1),
               "poles2": {k: len(v) for k, v in pool.items()},
               "poles1": {k: len(v) for k, v in pool1.items()},
               "outside_examples": miss[:10]}
        if a.out:
            os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
            with open(a.out, "w") as f:
                json.dump(res, f, ensure_ascii=False, indent=1)
            print("[out]", a.out, flush=True)
        return 0

    # ---- прогон овала по различным склейкам ----------------------------------
    uniq = sorted(set(raw))
    st = {"total": ntot, "glued_raw": len(raw), "distinct": len(uniq),
          "poles2": {k: len(v) for k, v in pool.items()},
          "poles1": {k: len(v) for k, v in pool1.items()},
          "splits": "%s" % (splits or "all"), "graphs": 0, "tau1": 0,
          "tau_gt1": 0, "tau_lt1": 0, "mt1": 0, "violations": 0,
          "best_cov": -1, "best_cov_tau1": -1, "tau1_min_missing": 10 ** 9,
          "examples": [], "mt1_examples": [], "viol_examples": []}
    for i, s in enumerate(uniq):
        nn = ord(s[0]) - 63
        adj = KG.g6_decode(s, nn)
        r = b.kriesell(nn, adj, node_limit=1 << 22, fast=True)
        if r is None:
            continue
        num, den, m, ncrit, ex = r
        st["graphs"] += 1
        if den == 0:
            st["tau_gt1"] += 1
            continue
        if num < den:
            st["tau_lt1"] += 1
        elif num == den:
            st["tau1"] += 1
        else:
            st["tau_gt1"] += 1
        cov = (ncrit * 1000) // m if m else -1
        if cov > st["best_cov"]:
            st["best_cov"] = cov
        if num == den > 0:
            miss = m - ncrit
            if miss < st["tau1_min_missing"]:
                st["tau1_min_missing"] = miss
            if cov > st["best_cov_tau1"]:
                st["best_cov_tau1"] = cov
                st["examples"] = [s]
            if miss == 0:
                st["mt1"] += 1
                ndeg2 = sum(1 for x in degs(adj, nn) if x == 2)
                if len(st["mt1_examples"]) < 20:
                    st["mt1_examples"].append([s, ndeg2, m, ncrit])
                if ndeg2 == 0:
                    st["violations"] += 1
                    if len(st["viol_examples"]) < 20:
                        st["viol_examples"].append(s)
        if a.checkpoint and a.out and (i + 1) % a.checkpoint == 0:
            st["partial"] = True
            st["done"] = i + 1
            tmp = a.out + ".tmp"
            with open(tmp, "w") as f:
                json.dump(st, f, indent=1, ensure_ascii=False)
            os.replace(tmp, a.out)
        if a.progress and (i + 1) % a.progress == 0:
            print("  ... %d/%d, tau==1 %d, mt1 %d, viol %d, покрытие %d‰, %.0fs"
                  % (i + 1, len(uniq), st["tau1"], st["mt1"], st["violations"],
                     st["best_cov_tau1"], time.time() - t0), flush=True)
    st["partial"] = False          # чекпойнт мог оставить True
    st["tau1_min_missing"] = None if st["tau1_min_missing"] == 10 ** 9 \
        else st["tau1_min_missing"]
    st["seconds"] = round(time.time() - t0, 1)
    print("\n=== n=%d через 2-суммы ===" % ntot)
    for k in ("glued_raw", "distinct", "graphs", "tau1", "tau_gt1", "tau_lt1",
              "best_cov", "best_cov_tau1", "tau1_min_missing", "mt1",
              "violations", "seconds"):
        print("  %-18s %s" % (k, st[k]), flush=True)
    if st["mt1"]:
        print("  !!! минимально 1-упорядоченные кубические графы получены склейкой !!!")
        for e in st["mt1_examples"][:10]:
            print("     ", e, flush=True)
    if a.out:
        d = os.path.dirname(os.path.abspath(a.out))
        os.makedirs(d, exist_ok=True)
        with open(a.out, "w") as f:
            json.dump(st, f, ensure_ascii=False, indent=1)
        print("[out]", a.out, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
