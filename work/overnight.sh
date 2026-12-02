#!/usr/bin/env bash
# work/overnight.sh — ночной мульти-прогон (v9) по свежим открытым графовым гипотезам.
#
# Пул целей (12 однографовых + 1 парная), приоритет сверху вниз:
#   0   WOWII #40      контроль закрытой кампании (p,b,f)
#   208 Kriesell       мин. 1-жёсткость => deg=2       (TOUGH)       [приоритет №1, свежак 2026-12-01]
#   84  WOWII #84      2*rad/minDeg <= tree            (BASIC,IND)   [claim PR #8494]
#   133 WOWII #133     rad + l^c4 <= path              (BASIC,NALPHA,IND)
#   189 WOWII #189     evenMax <= 1+sigma => гам.путь  (BASIC,HAM)
#   199 WOWII #199     tree <= kappa+2 => гам.путь     (IND,CONN,HAM)
#   201 Reed           2chi <= omega+Delta+2           (COL,ALPHA,BASIC)
#   202 Tuza           tau3 <= 2*nu3                   (TRI)
#   203 Burning        burning <= ceil(log3 n)+1       (BURN)        [claim PR]
#   204 Dean k=5       minDeg>=5 & !C5-фактор          (BASIC,CYC)
#   205 Sheehan        4-регулярный => hc != 1         (BASIC,HC)
#   206 Behzad-Vizing  chi'' <= Delta+2                (TOTAL,BASIC) [claim PR]
#   207 Vizing gamma(G)*gamma(H) <= gamma(G[]H)  — отдельный скан --vizing
#
# ВЫКЛЮЧЕНО: 210 TxGraffiti #3 — опровержение уже известно (cubic n=48, PR #8632/#7661);
#            гипотеза помечена RETIRED в multi_hunt.py, стадия txg3 из прогона убрана.
#
# Что изменилось v6.1 -> v9 (по Kriesell, см. work/KRIESELL_v9.md):
#   * v7: fi_kriesell — точный критерий минимальности за ОДИН проход 2^n
#         (вместо m полныхexact-жёсткостей): ребро e критично <=> есть S, где e
#         мост в G-S и c(G-S) >= |S|.
#   * v8: fi_kriesell_exh — движок полного перебора всех меченых графов на n
#         вершинах по реберной маске (фильтры степени/полосы рёбер, DP компонент,
#        Tarjan по witness-множествам), дробится на шары и.resume-able.
#   * v9: comp_limit (ранний выход счёта компонент), |S| <= n/2 (доказано: при
#         |S| > n/2 нельзя получить c(G-S) >= |S|), полоса рёбер --emin/--emax.
#   * починен градиент 208: раньше Hyp.phi() глушил вне-воротные значения в
#         -1e9+base, а MultiPool.offer() отсекает по -1e8 => пул и ILS были СЛЕПЫ
#         (400 случайных кубических графов, τ=1 у 127 — в пул не попал ни один).
#         Теперь 208 в GATE_SOFT: монотонная шкала (τ<1 < τ>1 < τ=1 по покрытию
#         критичными < mt1) и живой склон к минимальности.
#   * поэтому Kriesell идёт ДВУМЯ стадиями: доказательно-переборной kri9
#         (полный перебор n=9, delta>=3 — обязательное условие контрпримера)
#         и направленный ILS по регулярным затравкам kri10 (n=10..14, где
#         полный перебор уже невозможен).
#
# Логи/артефакты — строго в /home/c2412/projects/lean-lab:
#   work/logs/night_*.log, work/findings/, work/logs/night_summary.txt
#
# Запуск (отсоединённо, переживает закрытие сессии):
#   cd /home/c2412/projects/lean-lab && \
#   setsid nohup nice -n 15 bash work/overnight.sh > work/logs/night_master.log 2>&1 &
#   echo "PID=$!"
#
# Останов:  kill <PID> детей по PID (НЕ pkill -f)
# Прогресс: tail -f work/logs/night_master.log
# Находки:  python3 work/multi_hunt.py --report
# Сводка по перебору Kriesell: python3 work/kri_report.py work/findings/<...>.state.jsonl

set -u
cd /home/c2412/projects/lean-lab || exit 1
export PATH="$HOME/.local/bin:$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin"
export PYTHONUNBUFFERED=1

HUNT="nice -n 15 python3 work/multi_hunt.py"
LOGD=work/logs
mkdir -p "$LOGD" work/findings
QBBIN=${QBSOLVE_BIN:-/home/c2412/projects/qbsolve-mcp/qbsolve}
# NIGHT_SCALE=1 => этапы по 1% времени (дымовой прогон)
SC=${NIGHT_SCALE:-1000}
QB=""
[ -x "$QBBIN" ] && QB="--qb --qb-bin $QBBIN --qb-ms 400"

SUM=$LOGD/night_summary.txt
: > "$SUM"

say() { echo "[$(date +%H:%M:%S)] $*" | tee -a "$SUM"; }

stage() {
  local name="$1" secs="$2"; shift 2
  local log="$LOGD/night_${name}.log"
  say "START $name (${secs}s): $*"
  local t=$(( secs * SC / 1000 )); [ $t -lt 5 ] && t=5
  timeout -s KILL $(( t + 180 )) $HUNT --time "$t" "$@" > "$log" 2>&1
  local rc=$?
  local tail_line
  tail_line=$(grep -E "\[multi\] (готово|нарушения|НАРУШ|пул)" "$log" | tail -2 | tr '\n' ' ')
  say "DONE  $name rc=$rc :: ${tail_line:-см. $log}"
  grep -E "НАРУШ|violat|Counterexample|сертификат|LEAN OK" "$log" | tail -3 | tee -a "$SUM"
  return 0
}

# отдельная обёртка для движка полного перебора (не multi_hunt, resume по state.jsonl)
stage_exh() {
  local name="$1" secs="$2"; shift 2
  local log="$LOGD/night_${name}.log"
  local t=$(( secs * SC / 1000 )); [ $t -lt 60 ] && t=60
  say "START $name (wall ${t}s): $*"
  timeout -s KILL $(( t + 120 )) nice -n 15 python3 work/kriesell_exh.py "$@" > "$log" 2>&1
  local rc=$?
  say "DONE  $name rc=$rc :: $(grep -E 'контрпримеров|ИТОГО' "$log" | tail -1)"
  return 0
}

say "=== ночной мульти-прогон v9 begins ==="
python3 - <<'EOF' >> "$SUM" 2>&1
import ctypes
L = ctypes.CDLL("work/fast_invariants.so")
print(f"библиотека: fi_multi_version={L.fi_multi_version()} fi_max_n={L.fi_max_n()}")
for fn in ("fi_dom", "fi_tdom", "fi_iidom", "fi_sat", "fi_zf", "fi_tough",
           "fi_kriesell", "fi_kriesell_exh"):
    getattr(L, fn)          # ImportError = битая сборка
    print(f"  экспорт {fn}: ok")
EOF
readelf -d work/fast_invariants.so | grep NEEDED | tee -a "$SUM"

# --- 0. контроль: закрытая кампания по WOWII #40 обязана оставаться чистой ---
stage control40 420 --hyp 0 --nmin 8 --nmax 16 --pool 4000 --seed 4000

# --- 0.5 приоритет №1a: Kriesell, ДОКАЗТЕЛЬНЫЙ перебор нет-изоморфных графов ---
# Движок — work/kriesell_geng.py (geng -Cd3 -> graph6 -> fi_kriesell), а не
# перебор всех меченых масок: для n=9 это 84 151 класс вместо 68.7e9 масок
# (3.4 с против 2 ч), а сами классификаторы совпадают: суммы размеров орбит по
# |Aut| при n=7/n=8 точь-в-точь дают tau==1 и mt1 из labeled-скана.
# Законность цензы: существование контрпримера — свойство класса изоморфизма;
# 1-жёсткий граф не имеет сочленений => -C; вершина степени 2 и есть вывод
# гипотезы => контрпример имеет ndeg2=0 => delta>=3 => -d3.
# ВАЖНО про порядок: при полосе рёбер «mine:maxe» geng идёт вглубь (сначала
# графы с e=maxe, и это начальные отрезки реберного порядка со small cuts), а не
# по возрастанию e. Значит частичный чекпойнт полосы НЕ означает «перебраны все
# графы с e<=X»; доказывает только завершённый шар.
# v10: fi_kriesell_fast доказательно эквивалентен на двусвязных графах (см.
# work/KRIESELL_v10.md, п.1): ncrit и классы tau совпадают с точным режимом,
# x1.4-x2.1 быстрее. Каждый 8192-й граф дополнительно прогоняется точным
# режимом и сверяется (stat.xcheck_bad должно оставаться 0).
KRI_ARGS=(--fast 1 --xcheck 8192 --screen 1)  # v15: поли-экран lambda>=Delta перед овалом

stage_kri_geng() {            # $1=name $2=n $3..=диапазоны рёбер
  local name="$1" nn="$2"; shift 2
  local pids=() rc=0
  say "START $name: geng -Cd3 n=$nn, шары: $*"
  for r in "$@"; do
    local tag="${r/:/-}"
    timeout -s KILL 21600 nice -n 15 python3 work/kriesell_geng.py \
      --n "$nn" --min-deg 3 --biconn --erange "$r" --near-cap 12 \
      "${KRI_ARGS[@]}" \
      --ref-sample 25 --progress 2000000 --checkpoint 2000000 \
      --out "work/findings/kri_geng_n${nn}_${tag}.json" \
      > "$LOGD/night_${name}_${tag}.log" 2>&1 &
    pids+=($!)
  done
  for p in "${pids[@]}"; do wait "$p" || rc=1; done
  local v=0; for f in work/findings/kri_geng_n${nn}_*.json; do
    [ -f "$f" ] && v=$(( v + $(python3 -c "import json;print(json.load(open('$f'))['violations'])" 2>/dev/null || echo 0) ))
  done
  say "DONE  $name rc=$rc :: контрпримеров суммарно $v"
  return 0
}

# n=10 и n=11: по одному шару на диапазон, параллельно (8 потоков, nice 15)
stage_kri_geng kri10g 10 15:21 22:23 24:24 25:26 27:28 29:45
stage_kri_geng kri11g 11 17:25 26:27 28:28 29:29 30:30 31:32 33:55

# --- 0.5b классы целиком (полоса рёбер не нужна) ---
# Объёмы взяты из geng -u: n=12 d3-d4 = 325 470, n=13 d3-d4 = 3 314 337,
# кубические n=12/14/16 = 81 / 480 / 3 874.
stage_kri_class() {           # $1=name $2=n $3=min_deg $4=max_deg (0 = без верха)
  local name="$1" nn="$2" md="$3" xd="$4"
  local extra=()
  [ "$xd" -gt 0 ] && extra=(--max-deg "$xd")
  say "START $name: geng -Cd$md -D$xd n=$nn (целиком)"
  timeout -s KILL 21600 nice -n 15 python3 work/kriesell_geng.py \
    --n "$nn" --min-deg "$md" ${extra[@]+"${extra[@]}"} --biconn --near-cap 12 \
    "${KRI_ARGS[@]}" --ref-sample 80 --progress 200000 --checkpoint 500000 \
    --out "work/findings/${name}.json" > "$LOGD/night_${name}.log" 2>&1
  local rc=$? v=0
  [ -f "work/findings/${name}.json" ] && v=$(python3 -c \
    "import json;print(json.load(open('work/findings/${name}.json'))['violations'])" 2>/dev/null || echo 0)
  say "DONE  $name rc=$rc :: контрпримеров $v"
  return 0
}

stage_kri_class kri12c 12 3 3      # кубические n=12 (81)
stage_kri_class kri14c 14 3 3      # кубические n=14 (480)
stage_kri_class kri16c 16 3 3      # кубические n=16 (3 874)
stage_kri_class kri12d 12 3 4      # d3-d4 n=12 (325 470)
stage_kri_class kri13d 13 3 4      # d3-d4 n=13 (3 314 337)

# --- 0.5c структурная стадия: регулярные графы и лемма lambda=r ---
# lamfull_ncrit_nonzero обязан оставаться 0 — на нём висит сужение поиска
# («контрпример не может быть регулярным»). over_n_minus_4 уже дал исключение
# на n=18, граница ncrit<=n-4 больше не утверждается.
stage_kri_struct() {
  say "START krig18: kri_reg --n 18 --reg 3"
  timeout -s KILL 10800 nice -n 18 python3 work/kri_reg.py --n 18 --reg 3 \
    --out work/findings/kri_reg_n18_cubic.json > "$LOGD/night_krig18.log" 2>&1
  say "DONE  krig18 rc=$? :: $(python3 -c "
import json;d=json.load(open('work/findings/kri_reg_n18_cubic.json'))
print('tau1=%s lam3=%s lam_lt3=%s lamfull_ncrit>0=%s max_ncrit=%s over(n-4)=%s'%(
d['tau1'],d['lam_full'],d['lam_low'],d['lamfull_ncrit_nonzero'],d['max_ncrit'],d['over_n_minus_4']))" 2>/dev/null || echo 'нет json')"
  for spec in "13 4" "12 5"; do
    set -- $spec
    say "START lam$1r$2: kri_lamtest n=$1 reg=$2"
    timeout -s KILL 7200 nice -n 18 python3 work/kri_lamtest.py --n "$1" \
      --min-deg "$2" --max-deg "$2" --out "work/findings/kri_lam_n${1}_r${2}.json" \
      > "$LOGD/night_lam$1r$2.log" 2>&1
    say "DONE  lam$1r$2 rc=$? :: $(tail -n 2 "$LOGD/night_lam$1r$2.log" | head -n 1)"
  done
  return 0
}
stage_kri_struct

# --- 0.5d структурная стадия v12: лемма L1 (минимальные 2-рёберные разрезы) ---
# L1: ребро минимального 2-разреза критично всегда (Smin=1, D<=0, tau(G-e)<=1/2).
# Контрапозиция: некритичное ребро не лежит в 2-разрезе. Нарушение L1 = ошибка в
# библиотеке (доказательство в work/KRIESELL_v12.md), поэтому rc=1 здесь — это
# красный флаг, а не «нашёлся контрпример».
stage_kri_v12() {
  say "START v12check: kri_2eccheck (дифф. поверка fi_in2ec)"
  timeout -s KILL 1800 nice -n 18 python3 work/kri_2eccheck.py work/fast_invariants.so \
    > "$LOGD/night_v12check.log" 2>&1
  say "DONE  v12check rc=$? :: $(tail -n 3 "$LOGD/night_v12check.log" | head -n 1)"
  say "START h1: kri_h1check (L1 на случайных + кубике n=16)"
  timeout -s KILL 7200 nice -n 18 python3 work/kri_h1check.py --random 800 --geng 8 \
    --scan "16 -C -d3 -D3" --out work/findings/kri_h1_cubic16.json \
    > "$LOGD/night_h1.log" 2>&1
  say "DONE  h1 rc=$? :: $(tail -n 1 "$LOGD/night_h1.log")"
  for spec in "12 3 4" "14 3 3"; do
    set -- $spec
    say "START 2ec$1d$2$3: kri_2ecscan n=$1 d$2-$3"
    timeout -s KILL 3600 nice -n 18 python3 work/kri_2ecscan.py --n "$1" \
      --min-deg "$2" --max-deg "$3" --biconn \
      --out "work/findings/kri_2ec_n${1}_d${2}${3}.json" \
      > "$LOGD/night_2ec$1.log" 2>&1
    say "DONE  2ec$1 rc=$? :: $(tail -n 1 "$LOGD/night_2ec$1.log")"
  done
  return 0
}
stage_kri_v12

# ВАЖНО про замену work/fast_invariants.so: только mv (атомарная замена записи
# каталога), никогда cp поверх живого файла: cp переписывает тот же inode, и у всех
# работающих процессов mmap текст .so превращается в мусор -> SIGSEGV внутри
# библиотеки (проверено: так умерли 4 шара kri_lamtest на n=13, а скрипт вежливо
# напечатал [out], потому что pipe от geng закрылся). Новую библиотеку расшаривать
# через --so, живую менять только когда процессов с ней нет.

# --- 0.5e структурная стадия v13/v14/v15: лемма T, экран |S|<=3, точный lambda ---
# Здесь rc!=0 или ненулевой счётчик расхождений = красная библиотека: все три
# проверки дифференциальные (овал против независимого Python-эталона), контрпример
# Крисселя в них найти нельзя по построению.
stage_kri_v15() {
  say "START v13check: kri_tightcheck (лемма T: ncrit по тугим S)"
  timeout -s KILL 1800 nice -n 18 python3 work/kri_tightcheck.py \
    > "$LOGD/night_v13check.log" 2>&1
  say "DONE  v13check rc=$? :: $(grep -m1 -E 'РАСХОЖДЕНИЙ|проверено' "$LOGD/night_v13check.log")"
  say "START v14check: kri_screencheck (экран |S|<=3, точность/скорость)"
  timeout -s KILL 1800 nice -n 18 python3 work/kri_screencheck.py 16 -C -d3 -D3 --limit 4000 \
    > "$LOGD/night_v14check.log" 2>&1
  say "DONE  v14check rc=$? :: $(tail -n 1 "$LOGD/night_v14check.log")"
  say "START v15check: kri_lamcheck (Stoer-Wagner lambda + поли-экран)"
  timeout -s KILL 3600 nice -n 18 python3 work/kri_lamcheck.py \
    > "$LOGD/night_v15check.log" 2>&1
  say "DONE  v15check rc=$? :: $(grep -m1 -E 'РАСХОЖДЕНИЙ' "$LOGD/night_v15check.log")"
  # конструктор кубических 2-сумм: покрытие того же класса, что и geng -d3 -D3,
  # но без перебора 3-связных (их и так отбрасывает экран).
  say "START 2sum: kri_2sum --verify 16 (построение против geng)"
  timeout -s KILL 3600 nice -n 18 python3 work/kri_2sum.py --verify 16 --pieces 12 \
    > "$LOGD/night_2sum.log" 2>&1
  say "DONE  2sum rc=$? :: $(tail -n 1 "$LOGD/night_2sum.log")"
  # биекция «пул склеек <-> класс geng» (ловит битые кэши и тесты шарниров)
  say "START 2sum-bijection: kri_poolcheck n=14..20"
  for nn in 14 16 18 20; do
    case $nn in 14) L=139;; 16) L=1046;; 18) L=9398;; 20) L=101668;; esac
    timeout -s KILL 1200 nice -n 18 python3 work/kri_poolcheck.py \
      --pool "work/tmp/2sum/n$nn.txt" --class-lam2 "$L" \
      --out "work/findings/kriesell_poolcheck_n$nn.json" \
      >> "$LOGD/night_2sum_bijection.log" 2>&1 \
      || say "WARN  poolcheck n=$nn rc=$?"
  done
  say "DONE  2sum-bijection :: $(grep -c 'СОВПАЛО' "$LOGD/night_2sum_bijection.log" 2>/dev/null) из 4"
  # верификация n=20 по всему классу geng -C -d3 -D3 (497818 графов, ~150 c)
  say "START verify20: kri_verify20 (весь класс n=20 против конструкции)"
  timeout -s KILL 2400 nice -n 18 python3 work/kri_verify20.py --n 20 --res 0 --mod 1 \
    --out work/findings/kriesell_verify_n20.json \
    > "$LOGD/night_verify20.log" 2>&1
  say "DONE  verify20 rc=$? :: $(grep -m1 'verify20' "$LOGD/night_verify20.log")"
  # сводный отчёт по всем закрытым классам
  say "START census: kri_census -> work/findings/kriesell_census_summary.json"
  timeout -s KILL 900 nice -n 18 python3 work/kri_census.py \
    > "$LOGD/night_census.log" 2>&1
  say "DONE  census rc=$? :: $(tail -n 1 "$LOGD/night_census.log")"
  return 0
}
stage_kri_v15

# labeled-движок оставляем только как самопроверку (он же валидирует C против
# Python/Lean на n<=8, где перебор помещается целиком)
stage_exh kricheck 1800 --validate --min-deg 2

# --- 0.6 приоритет №1b: Kriesell, направленный ILS там, где перебор невозможен ---
# только 3-регулярные затравки + 2-switch (сохраняет степени): у кубических τ=1
# ~30% графов, узкое место — минимальность, её и растит новый градиент ncrit/ecrit.
stage kri10 3000 --focus 208 --reg 3 --nmin 10 --nmax 14 --pool 400 --cap 6 \
      --nodes 400000 --tough-nmax 14 --mt-nmax 14 --seed 20802 \
      --hill-every 2 --hill-depth 40 --hill-scan 600

# --- 1. дешёвые оракулы => самый глубокий перебор ---
# WOWII #84: rad/minDeg vs largest induced tree — свежий файл, open+sorry в HEAD
stage wow84 3000 --focus 84 --nmin 6 --nmax 18 --pool 10000 --nodes 250000 --seed 8401 $QB
# Dean k=5: нужен только mind + cyc5
stage dean5 2400 --focus 204 --nmin 6 --nmax 20 --pool 12000 --nodes 300000 --seed 20401 $QB
# Sheehan: 4-регулярные, hc с cap=2
stage sheehan 3000 --focus 205 --nmin 10 --nmax 20 --pool 12000 --nodes 300000 --seed 20501 $QB --hill-every 6 --hill-depth 120
# WOWII #133 / #189 / #199 — импликации с мягким Φ
stage wow133 1800 --focus 133 --nmin 7 --nmax 18 --pool 8000 --nodes 200000 --seed 13301 $QB
stage wow189 1800 --focus 189 --nmin 7 --nmax 18 --pool 8000 --nodes 200000 --seed 18901 $QB
stage wow199 1800 --focus 199 --nmin 7 --nmax 16 --pool 8000 --nodes 200000 --seed 19901 $QB

# --- 2. средний вес ---
stage reed 1500 --focus 201 --nmin 6 --nmax 14 --pool 6000 --nodes 200000 --seed 20101 $QB
stage tuza 1500 --focus 202 --nmin 6 --nmax 16 --pool 6000 --nodes 200000 --seed 20201
stage burning 1200 --focus 203 --nmin 6 --nmax 14 --pool 6000 --nodes 200000 --seed 20301

# --- 3. самые дорогие оракулы — маленькими n ---
# (Kriesell ушёл наверх, см. kri9/kri10; 210 TxGraffiti #3 исключена — RETIRED)
# Behzad-Vizing: тотальная раскраска ~90% времени оракула
stage total 1500 --focus 206 --nmin 4 --nmax 9 --pool 4000 --nodes 150000 \
       --total-nmax 9 --total-max-items 16 --total-rate 1.0 --seed 20601

# --- 4. парная гипотеза Vizing: полный перебор пар n1,n2 <= 4 ---
stage vizing 1800 --vizing --vizing-nmax 4 --seed 20701

# --- 5. широкий проход: весь пул одновременно, один проход на граф ---
# mt-nmax поднят до 16, но потолок жёсткости остаётся управляющим: в broad1 n<=12,
# в broad2 жёсткость включена до n=14, чтобы не платить 1.6 мс/граф на каждом
# измерении и не уронить пропускную способность.
stage broad1 4200 --nmin 6 --nmax 12 --pool 20000 --nodes 250000 --seed 50001 \
       --tough-nmax 12 --mt-nmax 16 --total-nmax 8 --total-rate 0.03 $QB
stage broad2 4200 --nmin 12 --nmax 20 --pool 20000 --nodes 250000 --seed 50002 \
       --tough-nmax 14 --mt-nmax 16 --total-nmax 0 --total-rate 0.0 $QB

say "=== найдено за ночь ==="
python3 work/multi_hunt.py --report 2>&1 | tail -30 | tee -a "$SUM"
for s in work/findings/kriesell_exh_n9_mindeg3.json.state.jsonl; do
  [ -f "$s" ] && python3 work/kri_report.py "$s" 2>&1 | tail -12 | tee -a "$SUM"
done
say "=== конец ==="
