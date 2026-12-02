/-
  LeanLab/Wow40Checks.lean — СГЕНЕРИРОВАН hunt_wow40.py 2026-11-29 17:41:51. Не править руками.

  Независимое подтверждение точности калькуляторов WOWII #40:
  для каждого образца значения f(G), b(G), p(G), посчитанные Python,
  доказаны в ядре Lean командой `decide` (полный перебор подмножеств).
  `sorry` в файле нет; список аксиом — в конце файла.
-/

import LeanLab.Wow40

set_option maxRecDepth 4000000
set_option maxHeartbeats 400000000
set_option Elab.async false

namespace Wow40Checks
open Wow40

/-- n = 5, |E| = 10, f = 2, b = 2, p = 1, D = 0, степени [4, 4, 4, 4, 4] -/
def g0 : BitGraph where
  n := 5
  adj := [30, 29, 27, 23, 15]

theorem g0_deg : degrees g0 = [4, 4, 4, 4, 4] := by decide

theorem g0_connected : connected g0 = true := by decide

theorem g0_f : f g0 = 2 := by decide

theorem g0_b : b g0 = 2 := by decide

theorem g0_p : p g0 = 1 := by decide

theorem g0_no_violate : violates g0 = false := by decide

/-- n = 5, |E| = 5, f = 4, b = 4, p = 1, D = -2, степени [2, 2, 2, 2, 2] -/
def g1 : BitGraph where
  n := 5
  adj := [18, 5, 10, 20, 9]

theorem g1_deg : degrees g1 = [2, 2, 2, 2, 2] := by decide

theorem g1_connected : connected g1 = true := by decide

theorem g1_f : f g1 = 4 := by decide

theorem g1_b : b g1 = 4 := by decide

theorem g1_p : p g1 = 1 := by decide

theorem g1_no_violate : violates g1 = false := by decide

/-- n = 5, |E| = 6, f = 4, b = 4, p = 1, D = -2, степени [3, 3, 3, 2, 1] -/
def g2 : BitGraph where
  n := 5
  adj := [22, 13, 11, 6, 1]

theorem g2_deg : degrees g2 = [3, 3, 3, 2, 1] := by decide

theorem g2_connected : connected g2 = true := by decide

theorem g2_f : f g2 = 4 := by decide

theorem g2_b : b g2 = 4 := by decide

theorem g2_p : p g2 = 1 := by decide

theorem g2_no_violate : violates g2 = false := by decide

/-- n = 6, |E| = 9, f = 4, b = 6, p = 1, D = 0, степени [3, 3, 3, 3, 3, 3] -/
def g3 : BitGraph where
  n := 6
  adj := [56, 56, 56, 7, 7, 7]

theorem g3_deg : degrees g3 = [3, 3, 3, 3, 3, 3] := by decide

theorem g3_connected : connected g3 = true := by decide

theorem g3_f : f g3 = 4 := by decide

theorem g3_b : b g3 = 6 := by decide

theorem g3_p : p g3 = 1 := by decide

theorem g3_no_violate : violates g3 = false := by decide

/-- n = 6, |E| = 12, f = 3, b = 4, p = 1, D = 0, степени [4, 4, 4, 4, 4, 4] -/
def g4 : BitGraph where
  n := 6
  adj := [60, 60, 51, 51, 15, 15]

theorem g4_deg : degrees g4 = [4, 4, 4, 4, 4, 4] := by decide

theorem g4_connected : connected g4 = true := by decide

theorem g4_f : f g4 = 3 := by decide

theorem g4_b : b g4 = 4 := by decide

theorem g4_p : p g4 = 1 := by decide

theorem g4_no_violate : violates g4 = false := by decide

/-- n = 6, |E| = 8, f = 4, b = 4, p = 1, D = -2, степени [3, 2, 2, 3, 3, 3] -/
def g5 : BitGraph where
  n := 6
  adj := [26, 9, 48, 35, 37, 28]

theorem g5_deg : degrees g5 = [3, 2, 2, 3, 3, 3] := by decide

theorem g5_connected : connected g5 = true := by decide

theorem g5_f : f g5 = 4 := by decide

theorem g5_b : b g5 = 4 := by decide

theorem g5_p : p g5 = 1 := by decide

theorem g5_no_violate : violates g5 = false := by decide

#print axioms g0_f
#print axioms g0_b
#print axioms g0_p
#print axioms g0_no_violate
#print axioms g1_f
#print axioms g1_b
#print axioms g1_p
#print axioms g1_no_violate
#print axioms g2_f
#print axioms g2_b
#print axioms g2_p
#print axioms g2_no_violate
#print axioms g3_f
#print axioms g3_b
#print axioms g3_p
#print axioms g3_no_violate
#print axioms g4_f
#print axioms g4_b
#print axioms g4_p
#print axioms g4_no_violate
#print axioms g5_f
#print axioms g5_b
#print axioms g5_p
#print axioms g5_no_violate

end Wow40Checks
