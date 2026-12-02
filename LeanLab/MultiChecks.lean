/-
  LeanLab/MultiChecks.lean — СГЕНЕРИРОВАН work/gen_multichecks.py.

  Оракул `LeanLab.Multi` сверяется с `work/fast_invariants.so`: каждое
  значение взято из `fi_bundle`, поэтому сборка падает ровно там, где Lean
  расходится с C-ядром. Те же значения независимо подтверждает
  `work/fi_reference.py`.

  Запуск: lake build LeanLab.MultiChecks
-/

import LeanLab.Multi

set_option maxRecDepth 8000000
set_option maxHeartbeats 2000000000
set_option Elab.async false

namespace MultiChecks
open Wow40 Multi

def k2 : BitGraph where
  n := 2
  adj := [2, 1]

theorem k2_degrees : degrees k2 = [1, 1] := by decide
theorem k2_n : k2.n = 2 := by decide
theorem k2_m : ecount k2 (full k2) = 1 := by decide
theorem k2_conn : connected k2 = true := by decide
theorem k2_mind : minDeg k2 = 1 := by decide
theorem k2_maxd : maxDeg k2 = 1 := by decide
theorem k2_secd : secDeg k2 = 1 := by decide
theorem k2_rad : rad k2 = 1 := by decide
theorem k2_diam : diam k2 = 1 := by decide
theorem k2_evenmax : evenMax k2 = 1 := by decide
theorem k2_c4 : hasC4 k2 = false := by decide
theorem k2_alpha : alpha k2 = 1 := by decide
theorem k2_omega : omega k2 = 2 := by decide
theorem k2_match : mu k2 = 1 := by decide
theorem k2_nalpha : nalpha k2 = 2 := by decide
theorem k2_f : Wow40.f k2 = 2 := by decide
theorem k2_b : Wow40.b k2 = 2 := by decide
theorem k2_p : Wow40.p k2 = 1 := by decide
theorem k2_tree : tree k2 = 2 := by decide
theorem k2_ipath : ipath k2 = 2 := by decide
theorem k2_kappa : kappa k2 = 1 := by decide
theorem k2_ham : ham k2 = true := by decide
theorem k2_hc : hc k2 4 = 0 := by decide
theorem k2_chi : chi k2 = 2 := by decide
theorem k2_tau3 : tau3 k2 = 0 := by decide
theorem k2_nu3 : nu3 k2 = 0 := by decide
theorem k2_burn : burn k2 = 2 := by decide
theorem k2_cyc5 : cycDiv k2 5 = false := by decide
theorem k2_cyc3 : cycDiv k2 3 = false := by decide
theorem k2_total : totalChromatic k2 = 3 := by decide
theorem k2_dom : dom k2 = 1 := by decide
theorem k2_tdom : tdom k2 = 2 := by decide
theorem k2_iidom : iidom k2 = 1 := by decide
theorem k2_sat : sat k2 = 1 := by decide
theorem k2_zf : zf k2 = 1 := by decide
theorem k2_toughn : toughNum k2 = 0 := by decide
theorem k2_toughd : toughDen k2 = 0 := by decide
theorem k2_v0 : violates40 k2 = false := by decide
theorem k2_v133 : violates133 k2 = false := by decide
theorem k2_v189 : violates189 k2 = false := by decide
theorem k2_v199 : violates199 k2 = false := by decide
theorem k2_v201 : violatesReed k2 = false := by decide
theorem k2_v202 : violatesTuza k2 = false := by decide
theorem k2_v203 : violatesBurn k2 = false := by decide
theorem k2_v204 : violatesDean5 k2 = false := by decide
theorem k2_v205 : violatesSheehan k2 = false := by decide
theorem k2_v84 : violates84 k2 = false := by decide
theorem k2_v210 : violatesTxg3 k2 = false := by decide

def k3 : BitGraph where
  n := 3
  adj := [6, 5, 3]

theorem k3_degrees : degrees k3 = [2, 2, 2] := by decide
theorem k3_n : k3.n = 3 := by decide
theorem k3_m : ecount k3 (full k3) = 3 := by decide
theorem k3_conn : connected k3 = true := by decide
theorem k3_mind : minDeg k3 = 2 := by decide
theorem k3_maxd : maxDeg k3 = 2 := by decide
theorem k3_secd : secDeg k3 = 2 := by decide
theorem k3_rad : rad k3 = 1 := by decide
theorem k3_diam : diam k3 = 1 := by decide
theorem k3_evenmax : evenMax k3 = 1 := by decide
theorem k3_c4 : hasC4 k3 = false := by decide
theorem k3_alpha : alpha k3 = 1 := by decide
theorem k3_omega : omega k3 = 3 := by decide
theorem k3_match : mu k3 = 1 := by decide
theorem k3_nalpha : nalpha k3 = 3 := by decide
theorem k3_f : Wow40.f k3 = 2 := by decide
theorem k3_b : Wow40.b k3 = 2 := by decide
theorem k3_p : Wow40.p k3 = 1 := by decide
theorem k3_tree : tree k3 = 2 := by decide
theorem k3_ipath : ipath k3 = 2 := by decide
theorem k3_kappa : kappa k3 = 2 := by decide
theorem k3_ham : ham k3 = true := by decide
theorem k3_hc : hc k3 4 = 1 := by decide
theorem k3_chi : chi k3 = 3 := by decide
theorem k3_tau3 : tau3 k3 = 1 := by decide
theorem k3_nu3 : nu3 k3 = 1 := by decide
theorem k3_burn : burn k3 = 2 := by decide
theorem k3_cyc5 : cycDiv k3 5 = false := by decide
theorem k3_cyc3 : cycDiv k3 3 = true := by decide
theorem k3_total : totalChromatic k3 = 3 := by decide
theorem k3_dom : dom k3 = 1 := by decide
theorem k3_tdom : tdom k3 = 2 := by decide
theorem k3_iidom : iidom k3 = 1 := by decide
theorem k3_sat : sat k3 = 1 := by decide
theorem k3_zf : zf k3 = 2 := by decide
theorem k3_toughn : toughNum k3 = 0 := by decide
theorem k3_toughd : toughDen k3 = 0 := by decide
theorem k3_v0 : violates40 k3 = false := by decide
theorem k3_v133 : violates133 k3 = false := by decide
theorem k3_v189 : violates189 k3 = false := by decide
theorem k3_v199 : violates199 k3 = false := by decide
theorem k3_v201 : violatesReed k3 = false := by decide
theorem k3_v202 : violatesTuza k3 = false := by decide
theorem k3_v203 : violatesBurn k3 = false := by decide
theorem k3_v204 : violatesDean5 k3 = false := by decide
theorem k3_v205 : violatesSheehan k3 = false := by decide
theorem k3_v84 : violates84 k3 = false := by decide
theorem k3_v210 : violatesTxg3 k3 = false := by decide

def k4 : BitGraph where
  n := 4
  adj := [14, 13, 11, 7]

theorem k4_degrees : degrees k4 = [3, 3, 3, 3] := by decide
theorem k4_n : k4.n = 4 := by decide
theorem k4_m : ecount k4 (full k4) = 6 := by decide
theorem k4_conn : connected k4 = true := by decide
theorem k4_mind : minDeg k4 = 3 := by decide
theorem k4_maxd : maxDeg k4 = 3 := by decide
theorem k4_secd : secDeg k4 = 3 := by decide
theorem k4_rad : rad k4 = 1 := by decide
theorem k4_diam : diam k4 = 1 := by decide
theorem k4_evenmax : evenMax k4 = 1 := by decide
theorem k4_c4 : hasC4 k4 = true := by decide
theorem k4_alpha : alpha k4 = 1 := by decide
theorem k4_omega : omega k4 = 4 := by decide
theorem k4_match : mu k4 = 2 := by decide
theorem k4_nalpha : nalpha k4 = 4 := by decide
theorem k4_f : Wow40.f k4 = 2 := by decide
theorem k4_b : Wow40.b k4 = 2 := by decide
theorem k4_p : Wow40.p k4 = 1 := by decide
theorem k4_tree : tree k4 = 2 := by decide
theorem k4_ipath : ipath k4 = 2 := by decide
theorem k4_kappa : kappa k4 = 3 := by decide
theorem k4_ham : ham k4 = true := by decide
theorem k4_hc : hc k4 4 = 3 := by decide
theorem k4_chi : chi k4 = 4 := by decide
theorem k4_tau3 : tau3 k4 = 2 := by decide
theorem k4_nu3 : nu3 k4 = 1 := by decide
theorem k4_burn : burn k4 = 2 := by decide
theorem k4_cyc5 : cycDiv k4 5 = false := by decide
theorem k4_cyc3 : cycDiv k4 3 = true := by decide
theorem k4_total : totalChromatic k4 = 5 := by decide
theorem k4_dom : dom k4 = 1 := by decide
theorem k4_tdom : tdom k4 = 2 := by decide
theorem k4_iidom : iidom k4 = 1 := by decide
theorem k4_sat : sat k4 = 2 := by decide
theorem k4_zf : zf k4 = 3 := by decide
theorem k4_toughn : toughNum k4 = 0 := by decide
theorem k4_toughd : toughDen k4 = 0 := by decide
theorem k4_v0 : violates40 k4 = false := by decide
theorem k4_v133 : violates133 k4 = false := by decide
theorem k4_v189 : violates189 k4 = false := by decide
theorem k4_v199 : violates199 k4 = false := by decide
theorem k4_v201 : violatesReed k4 = false := by decide
theorem k4_v202 : violatesTuza k4 = false := by decide
theorem k4_v203 : violatesBurn k4 = false := by decide
theorem k4_v204 : violatesDean5 k4 = false := by decide
theorem k4_v205 : violatesSheehan k4 = false := by decide
theorem k4_v84 : violates84 k4 = false := by decide
theorem k4_v210 : violatesTxg3 k4 = false := by decide

def k5 : BitGraph where
  n := 5
  adj := [30, 29, 27, 23, 15]

theorem k5_degrees : degrees k5 = [4, 4, 4, 4, 4] := by decide
theorem k5_n : k5.n = 5 := by decide
theorem k5_m : ecount k5 (full k5) = 10 := by decide
theorem k5_conn : connected k5 = true := by decide
theorem k5_mind : minDeg k5 = 4 := by decide
theorem k5_maxd : maxDeg k5 = 4 := by decide
theorem k5_secd : secDeg k5 = 4 := by decide
theorem k5_rad : rad k5 = 1 := by decide
theorem k5_diam : diam k5 = 1 := by decide
theorem k5_evenmax : evenMax k5 = 1 := by decide
theorem k5_c4 : hasC4 k5 = true := by decide
theorem k5_alpha : alpha k5 = 1 := by decide
theorem k5_omega : omega k5 = 5 := by decide
theorem k5_match : mu k5 = 2 := by decide
theorem k5_nalpha : nalpha k5 = 5 := by decide
theorem k5_f : Wow40.f k5 = 2 := by decide
theorem k5_b : Wow40.b k5 = 2 := by decide
theorem k5_p : Wow40.p k5 = 1 := by decide
theorem k5_tree : tree k5 = 2 := by decide
theorem k5_ipath : ipath k5 = 2 := by decide
theorem k5_kappa : kappa k5 = 4 := by decide
theorem k5_ham : ham k5 = true := by decide
theorem k5_chi : chi k5 = 5 := by decide
theorem k5_tau3 : tau3 k5 = 4 := by decide
theorem k5_nu3 : nu3 k5 = 2 := by decide
theorem k5_burn : burn k5 = 2 := by decide
theorem k5_cyc5 : cycDiv k5 5 = true := by decide
theorem k5_cyc3 : cycDiv k5 3 = true := by decide
theorem k5_dom : dom k5 = 1 := by decide
theorem k5_tdom : tdom k5 = 2 := by decide
theorem k5_iidom : iidom k5 = 1 := by decide
theorem k5_sat : sat k5 = 2 := by decide
theorem k5_zf : zf k5 = 4 := by decide
theorem k5_toughn : toughNum k5 = 0 := by decide
theorem k5_toughd : toughDen k5 = 0 := by decide
theorem k5_v0 : violates40 k5 = false := by decide
theorem k5_v133 : violates133 k5 = false := by decide
theorem k5_v189 : violates189 k5 = false := by decide
theorem k5_v199 : violates199 k5 = false := by decide
theorem k5_v201 : violatesReed k5 = false := by decide
theorem k5_v202 : violatesTuza k5 = false := by decide
theorem k5_v203 : violatesBurn k5 = false := by decide
theorem k5_v204 : violatesDean5 k5 = false := by decide
theorem k5_v84 : violates84 k5 = false := by decide
theorem k5_v210 : violatesTxg3 k5 = false := by decide

def c4 : BitGraph where
  n := 4
  adj := [10, 5, 10, 5]

theorem c4_degrees : degrees c4 = [2, 2, 2, 2] := by decide
theorem c4_n : c4.n = 4 := by decide
theorem c4_m : ecount c4 (full c4) = 4 := by decide
theorem c4_conn : connected c4 = true := by decide
theorem c4_mind : minDeg c4 = 2 := by decide
theorem c4_maxd : maxDeg c4 = 2 := by decide
theorem c4_secd : secDeg c4 = 2 := by decide
theorem c4_rad : rad c4 = 2 := by decide
theorem c4_diam : diam c4 = 2 := by decide
theorem c4_evenmax : evenMax c4 = 2 := by decide
theorem c4_c4 : hasC4 c4 = true := by decide
theorem c4_alpha : alpha c4 = 2 := by decide
theorem c4_omega : omega c4 = 2 := by decide
theorem c4_match : mu c4 = 2 := by decide
theorem c4_nalpha : nalpha c4 = 8 := by decide
theorem c4_f : Wow40.f c4 = 3 := by decide
theorem c4_b : Wow40.b c4 = 4 := by decide
theorem c4_p : Wow40.p c4 = 1 := by decide
theorem c4_tree : tree c4 = 3 := by decide
theorem c4_ipath : ipath c4 = 3 := by decide
theorem c4_kappa : kappa c4 = 2 := by decide
theorem c4_ham : ham c4 = true := by decide
theorem c4_hc : hc c4 4 = 1 := by decide
theorem c4_chi : chi c4 = 2 := by decide
theorem c4_tau3 : tau3 c4 = 0 := by decide
theorem c4_nu3 : nu3 c4 = 0 := by decide
theorem c4_burn : burn c4 = 2 := by decide
theorem c4_cyc5 : cycDiv c4 5 = false := by decide
theorem c4_cyc3 : cycDiv c4 3 = false := by decide
theorem c4_total : totalChromatic c4 = 4 := by decide
theorem c4_dom : dom c4 = 2 := by decide
theorem c4_tdom : tdom c4 = 2 := by decide
theorem c4_iidom : iidom c4 = 2 := by decide
theorem c4_sat : sat c4 = 2 := by decide
theorem c4_zf : zf c4 = 2 := by decide
theorem c4_toughn : toughNum c4 = 1 := by decide
theorem c4_toughd : toughDen c4 = 1 := by decide
theorem c4_v0 : violates40 c4 = false := by decide
theorem c4_v133 : violates133 c4 = false := by decide
theorem c4_v189 : violates189 c4 = false := by decide
theorem c4_v199 : violates199 c4 = false := by decide
theorem c4_v201 : violatesReed c4 = false := by decide
theorem c4_v202 : violatesTuza c4 = false := by decide
theorem c4_v203 : violatesBurn c4 = false := by decide
theorem c4_v204 : violatesDean5 c4 = false := by decide
theorem c4_v205 : violatesSheehan c4 = false := by decide
theorem c4_v84 : violates84 c4 = false := by decide
theorem c4_v208 : violatesKriesell c4 = false := by decide
theorem c4_v210 : violatesTxg3 c4 = false := by decide

def c5 : BitGraph where
  n := 5
  adj := [18, 5, 10, 20, 9]

theorem c5_degrees : degrees c5 = [2, 2, 2, 2, 2] := by decide
theorem c5_n : c5.n = 5 := by decide
theorem c5_m : ecount c5 (full c5) = 5 := by decide
theorem c5_conn : connected c5 = true := by decide
theorem c5_mind : minDeg c5 = 2 := by decide
theorem c5_maxd : maxDeg c5 = 2 := by decide
theorem c5_secd : secDeg c5 = 2 := by decide
theorem c5_rad : rad c5 = 2 := by decide
theorem c5_diam : diam c5 = 2 := by decide
theorem c5_evenmax : evenMax c5 = 3 := by decide
theorem c5_c4 : hasC4 c5 = false := by decide
theorem c5_alpha : alpha c5 = 2 := by decide
theorem c5_omega : omega c5 = 2 := by decide
theorem c5_match : mu c5 = 2 := by decide
theorem c5_nalpha : nalpha c5 = 10 := by decide
theorem c5_f : Wow40.f c5 = 4 := by decide
theorem c5_b : Wow40.b c5 = 4 := by decide
theorem c5_p : Wow40.p c5 = 1 := by decide
theorem c5_tree : tree c5 = 4 := by decide
theorem c5_ipath : ipath c5 = 4 := by decide
theorem c5_kappa : kappa c5 = 2 := by decide
theorem c5_ham : ham c5 = true := by decide
theorem c5_hc : hc c5 4 = 1 := by decide
theorem c5_chi : chi c5 = 3 := by decide
theorem c5_tau3 : tau3 c5 = 0 := by decide
theorem c5_nu3 : nu3 c5 = 0 := by decide
theorem c5_burn : burn c5 = 3 := by decide
theorem c5_cyc5 : cycDiv c5 5 = true := by decide
theorem c5_cyc3 : cycDiv c5 3 = false := by decide
theorem c5_total : totalChromatic c5 = 4 := by decide
theorem c5_dom : dom c5 = 2 := by decide
theorem c5_tdom : tdom c5 = 3 := by decide
theorem c5_iidom : iidom c5 = 2 := by decide
theorem c5_sat : sat c5 = 2 := by decide
theorem c5_zf : zf c5 = 2 := by decide
theorem c5_toughn : toughNum c5 = 1 := by decide
theorem c5_toughd : toughDen c5 = 1 := by decide
theorem c5_v0 : violates40 c5 = false := by decide
theorem c5_v133 : violates133 c5 = false := by decide
theorem c5_v189 : violates189 c5 = false := by decide
theorem c5_v199 : violates199 c5 = false := by decide
theorem c5_v201 : violatesReed c5 = false := by decide
theorem c5_v202 : violatesTuza c5 = false := by decide
theorem c5_v203 : violatesBurn c5 = false := by decide
theorem c5_v204 : violatesDean5 c5 = false := by decide
theorem c5_v205 : violatesSheehan c5 = false := by decide
theorem c5_v84 : violates84 c5 = false := by decide
theorem c5_v208 : violatesKriesell c5 = false := by decide
theorem c5_v210 : violatesTxg3 c5 = false := by decide

def c6 : BitGraph where
  n := 6
  adj := [34, 5, 10, 20, 40, 17]

theorem c6_degrees : degrees c6 = [2, 2, 2, 2, 2, 2] := by decide
theorem c6_n : c6.n = 6 := by decide
theorem c6_m : ecount c6 (full c6) = 6 := by decide
theorem c6_conn : connected c6 = true := by decide
theorem c6_mind : minDeg c6 = 2 := by decide
theorem c6_maxd : maxDeg c6 = 2 := by decide
theorem c6_secd : secDeg c6 = 2 := by decide
theorem c6_rad : rad c6 = 3 := by decide
theorem c6_diam : diam c6 = 3 := by decide
theorem c6_evenmax : evenMax c6 = 3 := by decide
theorem c6_c4 : hasC4 c6 = false := by decide
theorem c6_alpha : alpha c6 = 3 := by decide
theorem c6_omega : omega c6 = 2 := by decide
theorem c6_match : mu c6 = 3 := by decide
theorem c6_nalpha : nalpha c6 = 12 := by decide
theorem c6_f : Wow40.f c6 = 5 := by decide
theorem c6_b : Wow40.b c6 = 6 := by decide
theorem c6_p : Wow40.p c6 = 1 := by decide
theorem c6_tree : tree c6 = 5 := by decide
theorem c6_ipath : ipath c6 = 5 := by decide
theorem c6_kappa : kappa c6 = 2 := by decide
theorem c6_ham : ham c6 = true := by decide
theorem c6_hc : hc c6 4 = 1 := by decide
theorem c6_chi : chi c6 = 2 := by decide
theorem c6_tau3 : tau3 c6 = 0 := by decide
theorem c6_nu3 : nu3 c6 = 0 := by decide
theorem c6_burn : burn c6 = 3 := by decide
theorem c6_cyc5 : cycDiv c6 5 = false := by decide
theorem c6_cyc3 : cycDiv c6 3 = true := by decide
theorem c6_dom : dom c6 = 2 := by decide
theorem c6_tdom : tdom c6 = 4 := by decide
theorem c6_iidom : iidom c6 = 2 := by decide
theorem c6_sat : sat c6 = 2 := by decide
theorem c6_zf : zf c6 = 2 := by decide
theorem c6_toughn : toughNum c6 = 1 := by decide
theorem c6_toughd : toughDen c6 = 1 := by decide
theorem c6_v0 : violates40 c6 = false := by decide
theorem c6_v133 : violates133 c6 = false := by decide
theorem c6_v189 : violates189 c6 = false := by decide
theorem c6_v199 : violates199 c6 = false := by decide
theorem c6_v201 : violatesReed c6 = false := by decide
theorem c6_v202 : violatesTuza c6 = false := by decide
theorem c6_v203 : violatesBurn c6 = false := by decide
theorem c6_v204 : violatesDean5 c6 = false := by decide
theorem c6_v205 : violatesSheehan c6 = false := by decide
theorem c6_v84 : violates84 c6 = false := by decide
theorem c6_v208 : violatesKriesell c6 = false := by decide
theorem c6_v210 : violatesTxg3 c6 = false := by decide

def p3 : BitGraph where
  n := 3
  adj := [2, 5, 2]

theorem p3_degrees : degrees p3 = [1, 2, 1] := by decide
theorem p3_n : p3.n = 3 := by decide
theorem p3_m : ecount p3 (full p3) = 2 := by decide
theorem p3_conn : connected p3 = true := by decide
theorem p3_mind : minDeg p3 = 1 := by decide
theorem p3_maxd : maxDeg p3 = 2 := by decide
theorem p3_secd : secDeg p3 = 1 := by decide
theorem p3_rad : rad p3 = 1 := by decide
theorem p3_diam : diam p3 = 2 := by decide
theorem p3_evenmax : evenMax p3 = 2 := by decide
theorem p3_c4 : hasC4 p3 = false := by decide
theorem p3_alpha : alpha p3 = 2 := by decide
theorem p3_omega : omega p3 = 2 := by decide
theorem p3_match : mu p3 = 1 := by decide
theorem p3_nalpha : nalpha p3 = 4 := by decide
theorem p3_f : Wow40.f p3 = 3 := by decide
theorem p3_b : Wow40.b p3 = 3 := by decide
theorem p3_p : Wow40.p p3 = 1 := by decide
theorem p3_tree : tree p3 = 3 := by decide
theorem p3_ipath : ipath p3 = 3 := by decide
theorem p3_kappa : kappa p3 = 1 := by decide
theorem p3_ham : ham p3 = true := by decide
theorem p3_hc : hc p3 4 = 0 := by decide
theorem p3_chi : chi p3 = 2 := by decide
theorem p3_tau3 : tau3 p3 = 0 := by decide
theorem p3_nu3 : nu3 p3 = 0 := by decide
theorem p3_burn : burn p3 = 2 := by decide
theorem p3_cyc5 : cycDiv p3 5 = false := by decide
theorem p3_cyc3 : cycDiv p3 3 = false := by decide
theorem p3_total : totalChromatic p3 = 3 := by decide
theorem p3_dom : dom p3 = 1 := by decide
theorem p3_tdom : tdom p3 = 2 := by decide
theorem p3_iidom : iidom p3 = 1 := by decide
theorem p3_sat : sat p3 = 1 := by decide
theorem p3_zf : zf p3 = 1 := by decide
theorem p3_toughn : toughNum p3 = 1 := by decide
theorem p3_toughd : toughDen p3 = 2 := by decide
theorem p3_v0 : violates40 p3 = false := by decide
theorem p3_v133 : violates133 p3 = false := by decide
theorem p3_v189 : violates189 p3 = false := by decide
theorem p3_v199 : violates199 p3 = false := by decide
theorem p3_v201 : violatesReed p3 = false := by decide
theorem p3_v202 : violatesTuza p3 = false := by decide
theorem p3_v203 : violatesBurn p3 = false := by decide
theorem p3_v204 : violatesDean5 p3 = false := by decide
theorem p3_v205 : violatesSheehan p3 = false := by decide
theorem p3_v84 : violates84 p3 = false := by decide
theorem p3_v208 : violatesKriesell p3 = false := by decide
theorem p3_v210 : violatesTxg3 p3 = false := by decide

def p4 : BitGraph where
  n := 4
  adj := [2, 5, 10, 4]

theorem p4_degrees : degrees p4 = [1, 2, 2, 1] := by decide
theorem p4_n : p4.n = 4 := by decide
theorem p4_m : ecount p4 (full p4) = 3 := by decide
theorem p4_conn : connected p4 = true := by decide
theorem p4_mind : minDeg p4 = 1 := by decide
theorem p4_maxd : maxDeg p4 = 2 := by decide
theorem p4_secd : secDeg p4 = 1 := by decide
theorem p4_rad : rad p4 = 2 := by decide
theorem p4_diam : diam p4 = 3 := by decide
theorem p4_evenmax : evenMax p4 = 2 := by decide
theorem p4_c4 : hasC4 p4 = false := by decide
theorem p4_alpha : alpha p4 = 2 := by decide
theorem p4_omega : omega p4 = 2 := by decide
theorem p4_match : mu p4 = 2 := by decide
theorem p4_nalpha : nalpha p4 = 6 := by decide
theorem p4_f : Wow40.f p4 = 4 := by decide
theorem p4_b : Wow40.b p4 = 4 := by decide
theorem p4_p : Wow40.p p4 = 1 := by decide
theorem p4_tree : tree p4 = 4 := by decide
theorem p4_ipath : ipath p4 = 4 := by decide
theorem p4_kappa : kappa p4 = 1 := by decide
theorem p4_ham : ham p4 = true := by decide
theorem p4_hc : hc p4 4 = 0 := by decide
theorem p4_chi : chi p4 = 2 := by decide
theorem p4_tau3 : tau3 p4 = 0 := by decide
theorem p4_nu3 : nu3 p4 = 0 := by decide
theorem p4_burn : burn p4 = 2 := by decide
theorem p4_cyc5 : cycDiv p4 5 = false := by decide
theorem p4_cyc3 : cycDiv p4 3 = false := by decide
theorem p4_total : totalChromatic p4 = 3 := by decide
theorem p4_dom : dom p4 = 2 := by decide
theorem p4_tdom : tdom p4 = 2 := by decide
theorem p4_iidom : iidom p4 = 2 := by decide
theorem p4_sat : sat p4 = 1 := by decide
theorem p4_zf : zf p4 = 1 := by decide
theorem p4_toughn : toughNum p4 = 1 := by decide
theorem p4_toughd : toughDen p4 = 2 := by decide
theorem p4_v0 : violates40 p4 = false := by decide
theorem p4_v133 : violates133 p4 = false := by decide
theorem p4_v189 : violates189 p4 = false := by decide
theorem p4_v199 : violates199 p4 = false := by decide
theorem p4_v201 : violatesReed p4 = false := by decide
theorem p4_v202 : violatesTuza p4 = false := by decide
theorem p4_v203 : violatesBurn p4 = false := by decide
theorem p4_v204 : violatesDean5 p4 = false := by decide
theorem p4_v205 : violatesSheehan p4 = false := by decide
theorem p4_v84 : violates84 p4 = false := by decide
theorem p4_v208 : violatesKriesell p4 = false := by decide
theorem p4_v210 : violatesTxg3 p4 = false := by decide

def p6 : BitGraph where
  n := 6
  adj := [2, 5, 10, 20, 40, 16]

theorem p6_degrees : degrees p6 = [1, 2, 2, 2, 2, 1] := by decide
theorem p6_n : p6.n = 6 := by decide
theorem p6_m : ecount p6 (full p6) = 5 := by decide
theorem p6_conn : connected p6 = true := by decide
theorem p6_mind : minDeg p6 = 1 := by decide
theorem p6_maxd : maxDeg p6 = 2 := by decide
theorem p6_secd : secDeg p6 = 1 := by decide
theorem p6_rad : rad p6 = 3 := by decide
theorem p6_diam : diam p6 = 5 := by decide
theorem p6_evenmax : evenMax p6 = 3 := by decide
theorem p6_c4 : hasC4 p6 = false := by decide
theorem p6_alpha : alpha p6 = 3 := by decide
theorem p6_omega : omega p6 = 2 := by decide
theorem p6_match : mu p6 = 3 := by decide
theorem p6_nalpha : nalpha p6 = 10 := by decide
theorem p6_f : Wow40.f p6 = 6 := by decide
theorem p6_b : Wow40.b p6 = 6 := by decide
theorem p6_p : Wow40.p p6 = 1 := by decide
theorem p6_tree : tree p6 = 6 := by decide
theorem p6_ipath : ipath p6 = 6 := by decide
theorem p6_kappa : kappa p6 = 1 := by decide
theorem p6_ham : ham p6 = true := by decide
theorem p6_hc : hc p6 4 = 0 := by decide
theorem p6_chi : chi p6 = 2 := by decide
theorem p6_tau3 : tau3 p6 = 0 := by decide
theorem p6_nu3 : nu3 p6 = 0 := by decide
theorem p6_burn : burn p6 = 3 := by decide
theorem p6_cyc5 : cycDiv p6 5 = false := by decide
theorem p6_cyc3 : cycDiv p6 3 = false := by decide
theorem p6_dom : dom p6 = 2 := by decide
theorem p6_tdom : tdom p6 = 4 := by decide
theorem p6_iidom : iidom p6 = 2 := by decide
theorem p6_sat : sat p6 = 2 := by decide
theorem p6_zf : zf p6 = 1 := by decide
theorem p6_toughn : toughNum p6 = 1 := by decide
theorem p6_toughd : toughDen p6 = 2 := by decide
theorem p6_v0 : violates40 p6 = false := by decide
theorem p6_v133 : violates133 p6 = false := by decide
theorem p6_v189 : violates189 p6 = false := by decide
theorem p6_v199 : violates199 p6 = false := by decide
theorem p6_v201 : violatesReed p6 = false := by decide
theorem p6_v202 : violatesTuza p6 = false := by decide
theorem p6_v203 : violatesBurn p6 = false := by decide
theorem p6_v204 : violatesDean5 p6 = false := by decide
theorem p6_v205 : violatesSheehan p6 = false := by decide
theorem p6_v84 : violates84 p6 = false := by decide
theorem p6_v208 : violatesKriesell p6 = false := by decide
theorem p6_v210 : violatesTxg3 p6 = false := by decide

def s5 : BitGraph where
  n := 5
  adj := [30, 1, 1, 1, 1]

theorem s5_degrees : degrees s5 = [4, 1, 1, 1, 1] := by decide
theorem s5_n : s5.n = 5 := by decide
theorem s5_m : ecount s5 (full s5) = 4 := by decide
theorem s5_conn : connected s5 = true := by decide
theorem s5_mind : minDeg s5 = 1 := by decide
theorem s5_maxd : maxDeg s5 = 4 := by decide
theorem s5_secd : secDeg s5 = 1 := by decide
theorem s5_rad : rad s5 = 1 := by decide
theorem s5_diam : diam s5 = 2 := by decide
theorem s5_evenmax : evenMax s5 = 4 := by decide
theorem s5_c4 : hasC4 s5 = false := by decide
theorem s5_alpha : alpha s5 = 4 := by decide
theorem s5_omega : omega s5 = 2 := by decide
theorem s5_match : mu s5 = 1 := by decide
theorem s5_nalpha : nalpha s5 = 8 := by decide
theorem s5_f : Wow40.f s5 = 5 := by decide
theorem s5_b : Wow40.b s5 = 5 := by decide
theorem s5_p : Wow40.p s5 = 3 := by decide
theorem s5_tree : tree s5 = 5 := by decide
theorem s5_ipath : ipath s5 = 3 := by decide
theorem s5_kappa : kappa s5 = 1 := by decide
theorem s5_ham : ham s5 = false := by decide
theorem s5_hc : hc s5 4 = 0 := by decide
theorem s5_chi : chi s5 = 2 := by decide
theorem s5_tau3 : tau3 s5 = 0 := by decide
theorem s5_nu3 : nu3 s5 = 0 := by decide
theorem s5_burn : burn s5 = 2 := by decide
theorem s5_cyc5 : cycDiv s5 5 = false := by decide
theorem s5_cyc3 : cycDiv s5 3 = false := by decide
theorem s5_total : totalChromatic s5 = 5 := by decide
theorem s5_dom : dom s5 = 1 := by decide
theorem s5_tdom : tdom s5 = 2 := by decide
theorem s5_iidom : iidom s5 = 1 := by decide
theorem s5_sat : sat s5 = 1 := by decide
theorem s5_zf : zf s5 = 3 := by decide
theorem s5_toughn : toughNum s5 = 1 := by decide
theorem s5_toughd : toughDen s5 = 4 := by decide
theorem s5_v0 : violates40 s5 = false := by decide
theorem s5_v133 : violates133 s5 = false := by decide
theorem s5_v189 : violates189 s5 = false := by decide
theorem s5_v199 : violates199 s5 = false := by decide
theorem s5_v201 : violatesReed s5 = false := by decide
theorem s5_v202 : violatesTuza s5 = false := by decide
theorem s5_v203 : violatesBurn s5 = false := by decide
theorem s5_v204 : violatesDean5 s5 = false := by decide
theorem s5_v205 : violatesSheehan s5 = false := by decide
theorem s5_v84 : violates84 s5 = false := by decide
theorem s5_v208 : violatesKriesell s5 = false := by decide
theorem s5_v210 : violatesTxg3 s5 = false := by decide

def k33 : BitGraph where
  n := 6
  adj := [56, 56, 56, 7, 7, 7]

theorem k33_degrees : degrees k33 = [3, 3, 3, 3, 3, 3] := by decide
theorem k33_n : k33.n = 6 := by decide
theorem k33_m : ecount k33 (full k33) = 9 := by decide
theorem k33_conn : connected k33 = true := by decide
theorem k33_mind : minDeg k33 = 3 := by decide
theorem k33_maxd : maxDeg k33 = 3 := by decide
theorem k33_secd : secDeg k33 = 3 := by decide
theorem k33_rad : rad k33 = 2 := by decide
theorem k33_diam : diam k33 = 2 := by decide
theorem k33_evenmax : evenMax k33 = 3 := by decide
theorem k33_c4 : hasC4 k33 = true := by decide
theorem k33_alpha : alpha k33 = 3 := by decide
theorem k33_omega : omega k33 = 2 := by decide
theorem k33_match : mu k33 = 3 := by decide
theorem k33_nalpha : nalpha k33 = 18 := by decide
theorem k33_f : Wow40.f k33 = 4 := by decide
theorem k33_b : Wow40.b k33 = 6 := by decide
theorem k33_p : Wow40.p k33 = 1 := by decide
theorem k33_tree : tree k33 = 4 := by decide
theorem k33_ipath : ipath k33 = 3 := by decide
theorem k33_kappa : kappa k33 = 3 := by decide
theorem k33_ham : ham k33 = true := by decide
theorem k33_chi : chi k33 = 2 := by decide
theorem k33_tau3 : tau3 k33 = 0 := by decide
theorem k33_nu3 : nu3 k33 = 0 := by decide
theorem k33_burn : burn k33 = 3 := by decide
theorem k33_cyc5 : cycDiv k33 5 = false := by decide
theorem k33_cyc3 : cycDiv k33 3 = true := by decide
theorem k33_dom : dom k33 = 2 := by decide
theorem k33_tdom : tdom k33 = 2 := by decide
theorem k33_iidom : iidom k33 = 3 := by decide
theorem k33_sat : sat k33 = 3 := by decide
theorem k33_zf : zf k33 = 4 := by decide
theorem k33_toughn : toughNum k33 = 1 := by decide
theorem k33_toughd : toughDen k33 = 1 := by decide
theorem k33_v0 : violates40 k33 = false := by decide
theorem k33_v133 : violates133 k33 = false := by decide
theorem k33_v189 : violates189 k33 = false := by decide
theorem k33_v199 : violates199 k33 = false := by decide
theorem k33_v201 : violatesReed k33 = false := by decide
theorem k33_v202 : violatesTuza k33 = false := by decide
theorem k33_v203 : violatesBurn k33 = false := by decide
theorem k33_v204 : violatesDean5 k33 = false := by decide
theorem k33_v84 : violates84 k33 = false := by decide
theorem k33_v208 : violatesKriesell k33 = false := by decide
theorem k33_v210 : violatesTxg3 k33 = false := by decide

def paw : BitGraph where
  n := 4
  adj := [6, 5, 11, 4]

theorem paw_degrees : degrees paw = [2, 2, 3, 1] := by decide
theorem paw_n : paw.n = 4 := by decide
theorem paw_m : ecount paw (full paw) = 4 := by decide
theorem paw_conn : connected paw = true := by decide
theorem paw_mind : minDeg paw = 1 := by decide
theorem paw_maxd : maxDeg paw = 3 := by decide
theorem paw_secd : secDeg paw = 2 := by decide
theorem paw_rad : rad paw = 1 := by decide
theorem paw_diam : diam paw = 2 := by decide
theorem paw_evenmax : evenMax paw = 3 := by decide
theorem paw_c4 : hasC4 paw = false := by decide
theorem paw_alpha : alpha paw = 2 := by decide
theorem paw_omega : omega paw = 3 := by decide
theorem paw_match : mu paw = 2 := by decide
theorem paw_nalpha : nalpha paw = 5 := by decide
theorem paw_f : Wow40.f paw = 3 := by decide
theorem paw_b : Wow40.b paw = 3 := by decide
theorem paw_p : Wow40.p paw = 1 := by decide
theorem paw_tree : tree paw = 3 := by decide
theorem paw_ipath : ipath paw = 3 := by decide
theorem paw_kappa : kappa paw = 1 := by decide
theorem paw_ham : ham paw = true := by decide
theorem paw_hc : hc paw 4 = 0 := by decide
theorem paw_chi : chi paw = 3 := by decide
theorem paw_tau3 : tau3 paw = 1 := by decide
theorem paw_nu3 : nu3 paw = 1 := by decide
theorem paw_burn : burn paw = 2 := by decide
theorem paw_cyc5 : cycDiv paw 5 = false := by decide
theorem paw_cyc3 : cycDiv paw 3 = true := by decide
theorem paw_total : totalChromatic paw = 4 := by decide
theorem paw_dom : dom paw = 1 := by decide
theorem paw_tdom : tdom paw = 2 := by decide
theorem paw_iidom : iidom paw = 1 := by decide
theorem paw_sat : sat paw = 1 := by decide
theorem paw_zf : zf paw = 2 := by decide
theorem paw_toughn : toughNum paw = 1 := by decide
theorem paw_toughd : toughDen paw = 2 := by decide
theorem paw_v0 : violates40 paw = false := by decide
theorem paw_v133 : violates133 paw = false := by decide
theorem paw_v189 : violates189 paw = false := by decide
theorem paw_v199 : violates199 paw = false := by decide
theorem paw_v201 : violatesReed paw = false := by decide
theorem paw_v202 : violatesTuza paw = false := by decide
theorem paw_v203 : violatesBurn paw = false := by decide
theorem paw_v204 : violatesDean5 paw = false := by decide
theorem paw_v205 : violatesSheehan paw = false := by decide
theorem paw_v84 : violates84 paw = false := by decide
theorem paw_v208 : violatesKriesell paw = false := by decide
theorem paw_v210 : violatesTxg3 paw = false := by decide

def diamond : BitGraph where
  n := 4
  adj := [14, 5, 11, 5]

theorem diamond_degrees : degrees diamond = [3, 2, 3, 2] := by decide
theorem diamond_n : diamond.n = 4 := by decide
theorem diamond_m : ecount diamond (full diamond) = 5 := by decide
theorem diamond_conn : connected diamond = true := by decide
theorem diamond_mind : minDeg diamond = 2 := by decide
theorem diamond_maxd : maxDeg diamond = 3 := by decide
theorem diamond_secd : secDeg diamond = 2 := by decide
theorem diamond_rad : rad diamond = 1 := by decide
theorem diamond_diam : diam diamond = 2 := by decide
theorem diamond_evenmax : evenMax diamond = 2 := by decide
theorem diamond_c4 : hasC4 diamond = true := by decide
theorem diamond_alpha : alpha diamond = 2 := by decide
theorem diamond_omega : omega diamond = 3 := by decide
theorem diamond_match : mu diamond = 2 := by decide
theorem diamond_nalpha : nalpha diamond = 6 := by decide
theorem diamond_f : Wow40.f diamond = 3 := by decide
theorem diamond_b : Wow40.b diamond = 3 := by decide
theorem diamond_p : Wow40.p diamond = 1 := by decide
theorem diamond_tree : tree diamond = 3 := by decide
theorem diamond_ipath : ipath diamond = 3 := by decide
theorem diamond_kappa : kappa diamond = 2 := by decide
theorem diamond_ham : ham diamond = true := by decide
theorem diamond_hc : hc diamond 4 = 1 := by decide
theorem diamond_chi : chi diamond = 3 := by decide
theorem diamond_tau3 : tau3 diamond = 1 := by decide
theorem diamond_nu3 : nu3 diamond = 1 := by decide
theorem diamond_burn : burn diamond = 2 := by decide
theorem diamond_cyc5 : cycDiv diamond 5 = false := by decide
theorem diamond_cyc3 : cycDiv diamond 3 = true := by decide
theorem diamond_total : totalChromatic diamond = 4 := by decide
theorem diamond_dom : dom diamond = 1 := by decide
theorem diamond_tdom : tdom diamond = 2 := by decide
theorem diamond_iidom : iidom diamond = 1 := by decide
theorem diamond_sat : sat diamond = 1 := by decide
theorem diamond_zf : zf diamond = 2 := by decide
theorem diamond_toughn : toughNum diamond = 1 := by decide
theorem diamond_toughd : toughDen diamond = 1 := by decide
theorem diamond_v0 : violates40 diamond = false := by decide
theorem diamond_v133 : violates133 diamond = false := by decide
theorem diamond_v189 : violates189 diamond = false := by decide
theorem diamond_v199 : violates199 diamond = false := by decide
theorem diamond_v201 : violatesReed diamond = false := by decide
theorem diamond_v202 : violatesTuza diamond = false := by decide
theorem diamond_v203 : violatesBurn diamond = false := by decide
theorem diamond_v204 : violatesDean5 diamond = false := by decide
theorem diamond_v205 : violatesSheehan diamond = false := by decide
theorem diamond_v84 : violates84 diamond = false := by decide
theorem diamond_v208 : violatesKriesell diamond = false := by decide
theorem diamond_v210 : violatesTxg3 diamond = false := by decide

def bow : BitGraph where
  n := 7
  adj := [2, 45, 2, 2, 32, 82, 32]

theorem bow_degrees : degrees bow = [1, 4, 1, 1, 1, 3, 1] := by decide
theorem bow_n : bow.n = 7 := by decide
theorem bow_m : ecount bow (full bow) = 6 := by decide
theorem bow_conn : connected bow = true := by decide
theorem bow_mind : minDeg bow = 1 := by decide
theorem bow_maxd : maxDeg bow = 4 := by decide
theorem bow_secd : secDeg bow = 1 := by decide
theorem bow_rad : rad bow = 2 := by decide
theorem bow_diam : diam bow = 3 := by decide
theorem bow_evenmax : evenMax bow = 4 := by decide
theorem bow_c4 : hasC4 bow = false := by decide
theorem bow_alpha : alpha bow = 5 := by decide
theorem bow_omega : omega bow = 2 := by decide
theorem bow_match : mu bow = 2 := by decide
theorem bow_nalpha : nalpha bow = 12 := by decide
theorem bow_f : Wow40.f bow = 7 := by decide
theorem bow_b : Wow40.b bow = 7 := by decide
theorem bow_p : Wow40.p bow = 3 := by decide
theorem bow_tree : tree bow = 7 := by decide
theorem bow_ipath : ipath bow = 4 := by decide
theorem bow_kappa : kappa bow = 1 := by decide
theorem bow_ham : ham bow = false := by decide
theorem bow_hc : hc bow 4 = 0 := by decide
theorem bow_chi : chi bow = 2 := by decide
theorem bow_tau3 : tau3 bow = 0 := by decide
theorem bow_nu3 : nu3 bow = 0 := by decide
theorem bow_burn : burn bow = 3 := by decide
theorem bow_cyc5 : cycDiv bow 5 = false := by decide
theorem bow_cyc3 : cycDiv bow 3 = false := by decide
theorem bow_dom : dom bow = 2 := by decide
theorem bow_tdom : tdom bow = 2 := by decide
theorem bow_iidom : iidom bow = 3 := by decide
theorem bow_sat : sat bow = 1 := by decide
theorem bow_zf : zf bow = 3 := by decide
theorem bow_toughn : toughNum bow = 1 := by decide
theorem bow_toughd : toughDen bow = 4 := by decide
theorem bow_v0 : violates40 bow = false := by decide
theorem bow_v133 : violates133 bow = false := by decide
theorem bow_v189 : violates189 bow = false := by decide
theorem bow_v199 : violates199 bow = false := by decide
theorem bow_v201 : violatesReed bow = false := by decide
theorem bow_v202 : violatesTuza bow = false := by decide
theorem bow_v203 : violatesBurn bow = false := by decide
theorem bow_v204 : violatesDean5 bow = false := by decide
theorem bow_v205 : violatesSheehan bow = false := by decide
theorem bow_v84 : violates84 bow = false := by decide
theorem bow_v208 : violatesKriesell bow = false := by decide
theorem bow_v210 : violatesTxg3 bow = false := by decide

def k5m : BitGraph where
  n := 5
  adj := [30, 29, 27, 7, 7]

theorem k5m_degrees : degrees k5m = [4, 4, 4, 3, 3] := by decide
theorem k5m_n : k5m.n = 5 := by decide
theorem k5m_m : ecount k5m (full k5m) = 9 := by decide
theorem k5m_conn : connected k5m = true := by decide
theorem k5m_mind : minDeg k5m = 3 := by decide
theorem k5m_maxd : maxDeg k5m = 4 := by decide
theorem k5m_secd : secDeg k5m = 3 := by decide
theorem k5m_rad : rad k5m = 1 := by decide
theorem k5m_diam : diam k5m = 2 := by decide
theorem k5m_evenmax : evenMax k5m = 2 := by decide
theorem k5m_c4 : hasC4 k5m = true := by decide
theorem k5m_alpha : alpha k5m = 2 := by decide
theorem k5m_omega : omega k5m = 4 := by decide
theorem k5m_match : mu k5m = 2 := by decide
theorem k5m_nalpha : nalpha k5m = 8 := by decide
theorem k5m_f : Wow40.f k5m = 3 := by decide
theorem k5m_b : Wow40.b k5m = 3 := by decide
theorem k5m_p : Wow40.p k5m = 1 := by decide
theorem k5m_tree : tree k5m = 3 := by decide
theorem k5m_ipath : ipath k5m = 3 := by decide
theorem k5m_kappa : kappa k5m = 3 := by decide
theorem k5m_ham : ham k5m = true := by decide
theorem k5m_chi : chi k5m = 4 := by decide
theorem k5m_tau3 : tau3 k5m = 3 := by decide
theorem k5m_nu3 : nu3 k5m = 2 := by decide
theorem k5m_burn : burn k5m = 2 := by decide
theorem k5m_cyc5 : cycDiv k5m 5 = true := by decide
theorem k5m_cyc3 : cycDiv k5m 3 = true := by decide
theorem k5m_dom : dom k5m = 1 := by decide
theorem k5m_tdom : tdom k5m = 2 := by decide
theorem k5m_iidom : iidom k5m = 1 := by decide
theorem k5m_sat : sat k5m = 2 := by decide
theorem k5m_zf : zf k5m = 3 := by decide
theorem k5m_toughn : toughNum k5m = 3 := by decide
theorem k5m_toughd : toughDen k5m = 2 := by decide
theorem k5m_v0 : violates40 k5m = false := by decide
theorem k5m_v133 : violates133 k5m = false := by decide
theorem k5m_v189 : violates189 k5m = false := by decide
theorem k5m_v199 : violates199 k5m = false := by decide
theorem k5m_v201 : violatesReed k5m = false := by decide
theorem k5m_v202 : violatesTuza k5m = false := by decide
theorem k5m_v203 : violatesBurn k5m = false := by decide
theorem k5m_v204 : violatesDean5 k5m = false := by decide
theorem k5m_v84 : violates84 k5m = false := by decide
theorem k5m_v208 : violatesKriesell k5m = false := by decide
theorem k5m_v210 : violatesTxg3 k5m = false := by decide

def cube : BitGraph where
  n := 8
  adj := [26, 37, 74, 133, 161, 82, 164, 88]

theorem cube_degrees : degrees cube = [3, 3, 3, 3, 3, 3, 3, 3] := by decide
theorem cube_n : cube.n = 8 := by decide
theorem cube_m : ecount cube (full cube) = 12 := by decide
theorem cube_conn : connected cube = true := by decide
theorem cube_mind : minDeg cube = 3 := by decide
theorem cube_maxd : maxDeg cube = 3 := by decide
theorem cube_secd : secDeg cube = 3 := by decide
theorem cube_rad : rad cube = 3 := by decide
theorem cube_diam : diam cube = 3 := by decide
theorem cube_evenmax : evenMax cube = 4 := by decide
theorem cube_c4 : hasC4 cube = true := by decide
theorem cube_alpha : alpha cube = 4 := by decide
theorem cube_omega : omega cube = 2 := by decide
theorem cube_match : mu cube = 4 := by decide
theorem cube_nalpha : nalpha cube = 24 := by decide
theorem cube_ham : ham cube = true := by decide
theorem cube_chi : chi cube = 2 := by decide
theorem cube_cyc5 : cycDiv cube 5 = false := by decide
theorem cube_cyc3 : cycDiv cube 3 = true := by decide
theorem cube_v0 : violates40 cube = false := by decide
theorem cube_v133 : violates133 cube = false := by decide
theorem cube_v189 : violates189 cube = false := by decide
theorem cube_v199 : violates199 cube = false := by decide
theorem cube_v201 : violatesReed cube = false := by decide
theorem cube_v202 : violatesTuza cube = false := by decide
theorem cube_v203 : violatesBurn cube = false := by decide
theorem cube_v204 : violatesDean5 cube = false := by decide
theorem cube_v84 : violates84 cube = false := by decide
theorem cube_v208 : violatesKriesell cube = false := by decide
theorem cube_v210 : violatesTxg3 cube = false := by decide

/-! ### согласованность индексов гипотез -/

theorem idx_agree :
    (violatesN 0 k4 = violates40 k4) ∧ (violatesN 133 k4 = violates133 k4) ∧
      (violatesN 189 k4 = violates189 k4) ∧ (violatesN 199 k4 = violates199 k4) ∧
      (violatesN 201 k4 = violatesReed k4) ∧ (violatesN 202 k4 = violatesTuza k4) ∧
      (violatesN 203 k4 = violatesBurn k4) ∧ (violatesN 204 k4 = violatesDean5 k4) ∧
      (violatesN 205 k4 = violatesSheehan k4) ∧ (violatesN 84 k4 = violates84 k4) ∧
      (violatesN 208 k4 = violatesKriesell k4) ∧
      (violatesN 210 k4 = violatesTxg3 k4) := by
  decide

theorem toy_detect : violatesToy k5 = true := by decide
theorem toy_p4 : violatesToy p4 = false := by decide
theorem toy_m5 : ecount c5 (full c5) = 5 := by decide

/-! ### инварианты v6 на известной малой серии (значения сверены с литературой)

    γ(C6)=2, γ(C7)=3, γ_t(C_n)=⌊n/2⌋+1, Z(C_n)=2, Z(P_n)=1, Z(K_n)=n−1,
    Z(K_{m,n})=m+n−2, Z(Q3)=4, s(C_n)=⌊n/3⌋, t(Petersen)=4/3, t(K_n)=∞ -/

theorem dom_c6 : dom c6 = 2 := by decide
theorem dom_p6 : dom p6 = 2 := by decide
theorem dom_s5 : dom s5 = 1 := by decide
theorem dom_k33 : dom k33 = 2 := by decide
theorem dom_p4 : dom p4 = 2 := by decide
theorem dom_k4 : dom k4 = 1 := by decide
theorem tdom_c6 : tdom c6 = 4 := by decide
theorem tdom_c5 : tdom c5 = 3 := by decide
theorem tdom_p4 : tdom p4 = 2 := by decide
theorem iidom_c6 : iidom c6 = 2 := by decide
theorem iidom_c5 : iidom c5 = 2 := by decide
theorem iidom_k33 : iidom k33 = 3 := by decide
theorem zf_c6 : zf c6 = 2 := by decide
theorem zf_p4 : zf p4 = 1 := by decide
theorem zf_p6 : zf p6 = 1 := by decide
theorem zf_k4 : zf k4 = 3 := by decide
theorem zf_k33 : zf k33 = 4 := by decide
theorem sat_c6 : sat c6 = 2 := by decide
theorem sat_k4 : sat k4 = 2 := by decide
theorem sat_p4 : sat p4 = 1 := by decide
theorem tough_c5 : toughNum c5 = 1 ∧ toughDen c5 = 1 := by decide
theorem tough_p4 : toughNum p4 = 1 ∧ toughDen p4 = 2 := by decide
theorem tough_k4 : toughDen k4 = 0 := by decide

/-! ### Vizing (гипотеза 207): γ(G)·γ(H) ≤ γ(G □ H) -/

theorem vizing_k3_k2 : dom (cartesian k3 k2) = 2 ∧ dom k3 * dom k2 = 1 := by decide
theorem vizing_p3_p3 : dom (cartesian p3 p3) = 3 ∧ dom p3 * dom p3 = 1 := by decide
theorem vizing_k4_k2 : dom (cartesian k4 k2) = 2 ∧ dom k4 * dom k2 = 1 := by decide
theorem vizing_c4_k2 : dom (cartesian c4 k2) = 2 ∧ dom c4 * dom k2 = 2 := by decide
theorem vizing_p4_k2 : dom (cartesian p4 k2) = 3 ∧ dom p4 * dom k2 = 2 := by decide
theorem vizing_sizes :
    (cartesian k3 k2).n = 6 ∧ (cartesian p3 p3).n = 9 ∧ (cartesian k4 k2).n = 8 := by decide
theorem vizing_symm : dom (cartesian k3 k2) = dom (cartesian k2 k3) := by decide
theorem vizing_no_viol :
    [violatesVizing k3 k2, violatesVizing p3 p3, violatesVizing k4 k2,
     violatesVizing c4 k2, violatesVizing p4 k2, violatesVizing c5 k2]
    == List.replicate 6 false := by
  decide
/-! ### Kriesell (гипотеза 208) и WOWII #84 / TxGraffiti #3 -/

theorem kriesell_c4 : minimallyTough c4 1 1 = true ∧ countDegEq c4 2 = 4 := by decide
theorem kriesell_c5 : minimallyTough c5 1 1 = true ∧ violatesKriesell c5 = false := by decide
theorem kriesell_k4 : minimallyTough k4 1 1 = false := by decide
theorem kriesell_c6 : minimallyTough c6 1 1 = true ∧ violatesKriesell c6 = false := by decide
theorem wow84_c6 : deficiency84 c6 = 0 ∧ violates84 c6 = false := by decide
theorem wow84_c4 : rad c4 = 2 ∧ minDeg c4 = 2 ∧ deficiency84 c4 = 0 := by decide
theorem txg3_c6 : deficiencyTxg3 c6 = 0 ∧ violatesTxg3 c6 = false := by decide
theorem txg3_k33 : deficiencyTxg3 k33 = 0 := by decide
theorem no_false_pos :
    [violates40 k4, violates133 k4, violates189 k4, violates199 k4, violatesReed k4,
     violatesTuza k4, violatesBurn k4, violatesDean5 k4, violatesSheehan k4,
     violates84 k4, violatesKriesell k4, violatesTxg3 k4,
     violates40 c6, violates133 c6, violates84 c6, violatesKriesell c6,
     violatesTxg3 c6, violatesKriesell k33, violates84 k33, violatesTxg3 k33]
    == List.replicate 20 false := by
  decide

end MultiChecks
