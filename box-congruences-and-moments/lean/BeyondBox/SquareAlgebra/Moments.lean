module

public import BeyondBox.SquareAlgebra.Example
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-!
# Newton sums of the specialized quintic from the power basis
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra.Example

open Module

def powerTr : ℕ → ℤ
  | 0 => 5
  | 1 => -19
  | 2 => 2937
  | 3 => -40696
  | 4 => 2715041
  | 5 => -49290494
  | 6 => 2696902650
  | 7 => -57787512256
  | 8 => 2773354942609
  | _ => 0

variable {L : Type*} [Field L] [CharZero L] (B : Basis (Fin 5) ℚ L)
  {y : L} (hb : ∀ i, B i = y ^ i.val) (h : g y = 0)

include hb in
private theorem trace_formula (k : ℕ) :
    Algebra.trace ℚ L (y^k) = ∑ i : Fin 5, B.repr (y^(k+i.val)) i := by
  rw [Algebra.trace_eq_matrix_trace B, Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hb, pow_add]

include hb h in
set_option maxHeartbeats 2400000 in
theorem power_trace {k : ℕ} (hk : k ≤ 8) : Algebra.trace ℚ L (y^k) = powerTr k := by
  have e0 : y ^ 0 = B 0 := (hb 0).symm
  have e1 : y ^ 1 = B 1 := (hb 1).symm
  have e2 : y ^ 2 = B 2 := (hb 2).symm
  have e3 : y ^ 3 = B 3 := (hb 3).symm
  have e4 : y ^ 4 = B 4 := (hb 4).symm
  unfold g at h
  have e5 : y ^ 5 = (1681925 : ℚ) • B 0 + (-397593 : ℚ) • B 1 +
      (13193 : ℚ) • B 2 + (1288 : ℚ) • B 3 + (-19 : ℚ) • B 4 := by
    simp [hb, Algebra.smul_def, map_ofNat]
    linear_combination h
  have e6 : y ^ 6 = (-31956575 : ℚ) • B 0 + (9236192 : ℚ) • B 1 +
      (-648260 : ℚ) • B 2 + (-11279 : ℚ) • B 3 + (1649 : ℚ) • B 4 := by
    simp [hb, Algebra.smul_def, map_ofNat]
    linear_combination (y - 19) * h
  have e7 : y ^ 7 = (2773494325 : ℚ) • B 0 + (-687587432 : ℚ) • B 1 +
      (30991449 : ℚ) • B 2 + (1475652 : ℚ) • B 3 + (-42610 : ℚ) • B 4 := by
    simp [hb, Algebra.smul_def, map_ofNat]
    linear_combination (y^2 - 19*y + 1649) * h
  have e8 : y ^ 8 = (-71666824250 : ℚ) • B 0 + (19714932055 : ℚ) • B 1 +
      (-1249741162 : ℚ) • B 2 + (-23890231 : ℚ) • B 3 + (2285242 : ℚ) • B 4 := by
    simp [hb, Algebra.smul_def, map_ofNat]
    linear_combination (y^3 - 19*y^2 + 1649*y - 42610) * h
  have ht (i : Fin 5) : Algebra.trace ℚ L (B i) = powerTr i.val := by
    rw [hb, trace_formula B hb, Fin.sum_univ_five]
    fin_cases i
    · change B.repr (y ^ 0) 0 + B.repr (y ^ 1) 1 + B.repr (y ^ 2) 2 +
        B.repr (y ^ 3) 3 + B.repr (y ^ 4) 4 = ((powerTr 0 : ℤ) : ℚ)
      rw [e0, e1, e2, e3, e4]
      norm_num [powerTr, Finsupp.single_apply]
    · change B.repr (y ^ 1) 0 + B.repr (y ^ 2) 1 + B.repr (y ^ 3) 2 +
        B.repr (y ^ 4) 3 + B.repr (y ^ 5) 4 = ((powerTr 1 : ℤ) : ℚ)
      rw [e1, e2, e3, e4, e5]
      norm_num [powerTr, Finsupp.single_apply]
    · change B.repr (y ^ 2) 0 + B.repr (y ^ 3) 1 + B.repr (y ^ 4) 2 +
        B.repr (y ^ 5) 3 + B.repr (y ^ 6) 4 = ((powerTr 2 : ℤ) : ℚ)
      rw [e2, e3, e4, e5, e6]
      norm_num [powerTr, Finsupp.single_apply]
    · change B.repr (y ^ 3) 0 + B.repr (y ^ 4) 1 + B.repr (y ^ 5) 2 +
        B.repr (y ^ 6) 3 + B.repr (y ^ 7) 4 = ((powerTr 3 : ℤ) : ℚ)
      rw [e3, e4, e5, e6, e7]
      norm_num [powerTr, Finsupp.single_apply]
    · change B.repr (y ^ 4) 0 + B.repr (y ^ 5) 1 + B.repr (y ^ 6) 2 +
        B.repr (y ^ 7) 3 + B.repr (y ^ 8) 4 = ((powerTr 4 : ℤ) : ℚ)
      rw [e4, e5, e6, e7, e8]
      norm_num [powerTr, Finsupp.single_apply]
  interval_cases k
  · rw [e0, ht]
    norm_num [powerTr]
  · rw [e1, ht]
    norm_num [powerTr]
  · rw [e2, ht]
    norm_num [powerTr]
  · rw [e3, ht]
    norm_num [powerTr]
  · rw [e4, ht]
    norm_num [powerTr]
  · rw [e5]
    norm_num [powerTr, ht]
  · rw [e6]
    norm_num [powerTr, ht]
  · rw [e7]
    norm_num [powerTr, ht]
  · rw [e8]
    norm_num [powerTr, ht]

end BeyondBox.SquareAlgebra.Example
