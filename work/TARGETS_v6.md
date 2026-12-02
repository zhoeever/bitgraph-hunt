# Пул целей v6.1 — 12 свежих открытых гипотез + 1 парная (снимок formal-conjectures 0cad5b95, 2026-12-01)

Источники обновлены: `work/research/formal-conjectures-HEAD` @ `0cad5b952cd6db11cf9d9b0e014a4d692553e882`
(коммит 2026-12-01 04:34 UTC), открытые PR: **1321** (`work/research/prs_open_all.json`),
Palomar: живой API недоступен (HTTP 400/таймауты), использованы локальные срезы
`screen2.json` / `screen3.json` / `palomar_tokens.json` от 2026-11-29…30.

Изменения ревью 2026-12-01 (v6 → v6.1):
* **210 TxGraffiti #3 выключена полностью** — опровержение уже известно (cubic n=48, PR #8632/#7661).
  Убран из `HYP_ORDER`, помечена в `RETIRED` (код/Φ/ворота и Lean-оракул оставлены для регресса;
  `--focus 210` теперь отказывает), стадия `txg3` удалена из `work/overnight.sh`.
* **208 Kriesell — приоритет №1**: идёт сразу после `control40`, пределы подняты до
  `--nmax 16 --mt-nmax 16` (+ отдельный `--tough-nmax 16`), бюджет стадии 3000s → 4200s.
* Введён `--tough-nmax` (потолок точной жёсткости по n), замеры стоимости: n=12 → 0.11 мс/граф,
  n=14 → 0.39, n=16 → 1.64 ( против 0.02 мс у BASIC ) — поэтому в широких стадиях жёсткость
  включена только до n=12 (broad1) / n=14 (broad2), а `--mt-nmax 16` стоит везде, где это бесплатно.

## Однографовые цели (приоритет = порядок в `HYP_ORDER`)

| # | ID | Гипотеза | Файл в HEAD | Дата | Утверждение (конечный вариант) | Инварианты (C v6) | Tiers / режим | Новизна-скринка |
|---|----|----------|-------------|------|-------------------------------|-------------------|---------------|------------------|
| 1 | 0 | WOWII #40 (контроль) | WrittenOnTheWallII/GraphConjecture40 | 2026-09-18 | регресс-гейт закрытой кампании | p, b, f | BASIC,FBP | — |
| 2 | **208** | **Kriesell (мин. 1-жёсткость)** | **Mathoverflow/210811** | **2026-12-01** | **минимально 1-жёсткий ⇒ ∃ вершина степени 2** | **toughn, toughd (+mt1, ndeg2)** | **BASIC,TOUGH, n≤16, mt≤16** | **0 PR, 0 Palomar — самый свежий файл** |
| 3 | 84 | WOWII #84 | GraphConjecture84 | 2026-10-23 | 2·rad(G) ≤ δ(G)·tree(G) | rad, mind, tree | BASIC,IND | PR #8494 «prove conjecture 84» (не влит) |
| 4 | 133 | WOWII #133 | GraphConjecture133 | 2026-09-18 | rad + ℓ(C4) ≤ path | rad, c4, nalpha, ipath | BASIC,NALPHA,IND | чисто |
| 5 | 189 | WOWII #189 | GraphConjecture189 | 2026-10-23 | evenMax ≤ 1+σ ⇒ гам. путь | secd, evenmax, ham | BASIC,HAM | чисто |
| 6 | 199 | WOWII #199 | GraphConjecture199 | 2026-10-23 | tree ≤ κ+2 ⇒ гам. путь | tree, kappa, ham | IND,CONN,HAM | частичная отметка Palomar |
| 7 | 201 | Reed (конечный) | Paper/ReedOmegaDeltaChi | 2026-09-18 | 2χ ≤ ω+Δ+2 | chi, omega, maxd | COL,ALPHA,BASIC | чисто |
| 8 | 202 | Tuza (треугольники) | Wikipedia/TuzaConjecture | 2026-10-23 | τ₃ ≤ 2·ν₃ | tau3, nu3 | TRI | чисто |
| 9 | 203 | Burning number | Paper/BurningNumberConjecture | 2026-10-23 | burn ≤ ⌈log₃ n⌉+1 | burn | BURN | есть PR-формализация варианта |
| 10 | 204 | Dean k=5 | Arxiv/2605.02731/DeanCycles | 2026-10-14 | δ≥5 и нет C5-фактора ⇒ … | mind, cyc5 | BASIC,CYC | чисто |
| 11 | 205 | Sheehan | Wikipedia/LovaszPlummerConjecture | 2026-10-29 | 4-регулярный ⇒ hc ≠ 1 | mind, maxd, hc | BASIC,HC, qubo=regular4 | чисто |
| 12 | 206 | Behzad–Vizing | Wikipedia/TotalColoringConjecture | 2026-10-23 | χ″ ≤ Δ+2 | total, maxd | TOTAL,BASIC | есть PR-варианты |
| — | ~~210~~ | ~~TxGraffiti #3~~ | Arxiv/2507.17780/3 | 2026-09-27 | 3-регулярный ⇒ i(G) ≤ μ*(G) | iidom, sat | **ВЫКЛЮЧЕНА (RETIRED)** | контрпример уже известен: cubic n=48 (PR #8632/#7661) |

## Парная цель (отдельный скан)

| ID | Гипотеза | Файл | Дата | Утверждение | Инварианты | Скринка |
|----|----------|------|------|-------------|------------|---------|
| 207 | Vizing (декартово произведение) | Wikipedia/VizingConjecture | 2026-11-30 | γ(G)·γ(H) ≤ γ(G□H) | dom + cartesian | PR #7660 формализует только варианты Clark-Suen / Suen-Tarr |

## Порядок стадий `work/overnight.sh` (v6.1, суммарно ≈ 9.8 ч + страховка timeout)

| Стадия | Цель | Лимиты |
|--------|------|--------|
| control40 (420s) | 0 | n 8–16 |
| **kriesell (4200s)** | **208** | **n 6–16, `--tough-nmax 16 --mt-nmax 16`, hill 8/80** |
| wow84 (3000s) | 84 | n 6–18 |
| dean5 (2400s) | 204 | n 6–20 |
| sheehan (3000s) | 205 | n 10–20, regular4 |
| wow133 / wow189 (1800s) | 133, 189 | n 7–18 |
| wow199 (1800s) | 199 | n 7–16 |
| reed / tuza / burning (1500/1500/1200s) | 201, 202, 203 | n 6–16 |
| total (1500s) | 206 | n 4–9, total-rate 1.0 |
| vizing (1800s) | 207 (пары) | vizing-nmax 4 |
| broad1 (4200s) | весь пул | n 6–12, `--tough-nmax 12 --mt-nmax 16`, total-rate 0.03 |
| broad2 (4200s) | весь пул | n 12–20, `--tough-nmax 14 --mt-nmax 16`, total выключен |

## Готовность конвейера (проверено 2026-12-01 14:58)

* `work/fast_invariants.so`: **v6**, `fi_max_n=22`, NEEDED = `libc.so.6`, `ld-linux-x86-64.so.2` — **без libgcc_s/libstdc++**.
* Экспорты `fi_dom`, `fi_tdom`, `fi_iidom`, `fi_sat`, `fi_zf`, `fi_tough` видны из ctypes.
* `python3 work/multi_hunt.py --selftest --selftest-lean --mt-nmax 16` → **ВСЕ ПРОВЕРКИ ПРОЙДЕНЫ** (rc=0):
  перебор связных n≤6 = 27 476 графов, 0 расхождений инвариантов/предикатов, 0 ложных нарушений;
  Kriesell в списке гейтов (75 графов с воротами, 0 нарушений); Vizing 128 пар — 0 нарушений;
  Kriesell C4 `tau=1/1 mt1=True ndeg2=4`, C5 `1/1 mt1=True ndeg2=5`, K4 `mt1=None viol=False`;
  Lean↔C 22 графа 0 расхождений; рендеры сертификатов 208/133/84/Vizing собраны.
* Прогон `--focus 208 --nmin 13 --nmax 16 --tough-nmax 16 --mt-nmax 16 --time 40`: 25 073 уникальных
  графа (~630/с), пул непуст, лучший Φ = 10, нарушений 0 — поднятые пределы реально работают на n=13…16.
* `LeanLab/MultiChecks.lean`: 983 строки, 842 theorem, `lake build` — успешно.
* `work/overnight.sh`: `bash -n` ok, 15 стадий (без txg3).

## Запуск

```sh
cd /home/c2412/projects/lean-lab && \
  setsid nohup nice -n 15 bash work/overnight.sh > work/logs/night_master.log 2>&1 & \
  echo PID=$!
```

Мониторинг / остановка (без `pkill -f`):

```sh
tail -f work/logs/night_master.log          # ход ночи
cat work/logs/night_summary.txt             # стадии и находки
python3 work/multi_hunt.py --report         # найденные контрпримеры
kill <PID>                                  # остановка конкретного процесса
```

Одиночные прогоны:

```sh
python3 work/multi_hunt.py --focus 208 --nmin 6 --nmax 16 --pool 6000 --nodes 250000 \
        --tough-nmax 16 --mt-nmax 16 --seed 20801 --qb          # Kriesell (приоритет №1)
python3 work/multi_hunt.py --vizing --vizing-nmax 4 --seed 20701 # Vizing γ
python3 work/multi_hunt.py --time 1800 --nmin 12 --nmax 20 --pool 20000 \
        --tough-nmax 14 --mt-nmax 16 --qb                        # широкий
```
