module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A finite ultrametric kernel

Entry i,j at depth r is the length of common initial segment, clipped
at r. The definition permits repetitions among the marks.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Classical

namespace BeyondBox.Discs

variable {ι : Type*} [Fintype ι] {x y r s : ℝ}

structure Kernel (ι : Type*) where
  atDepth : ι → ι → ℝ → ℝ
  self : ∀ i r, 0 ≤ r → atDepth i i r = r
  bounds : ∀ i j r, 0 ≤ r → 0 ≤ atDepth i j r ∧ atDepth i j r ≤ r
  symm : ∀ i j r, atDepth i j r = atDepth j i r
  clip : ∀ i j r s, 0 ≤ r → r ≤ s → atDepth i j r = min r (atDepth i j s)
  triangle : ∀ i j k r, 0 ≤ r →
    min (atDepth i j r) (atDepth j k r) ≤ atDepth i k r
  continuous : ∀ i j, Continuous (atDepth i j)

namespace Kernel

variable (D : Kernel ι)

omit [Fintype ι] in
theorem mono (i j : ι) (hr : 0 ≤ r) (hs : r ≤ s) :
    D.atDepth i j r ≤ D.atDepth i j s :=
  (D.clip i j r s hr hs).trans_le (min_le_right _ _)

omit [Fintype ι] in
theorem agree (i j : ι) (hr : 0 ≤ r) (h : D.atDepth i j r = r) (k : ι) :
    D.atDepth i k r = D.atDepth j k r := by
  have hl := D.triangle i j k r hr
  have hu := D.triangle j i k r hr
  rw [h,min_eq_right (D.bounds j k _ hr).2] at hl
  rw [D.symm j i,h,min_eq_right (D.bounds i k _ hr).2] at hu
  exact le_antisymm hu hl

def mass (w : ι → ℝ) (i : ι) (r : ℝ) := ∑ j, w j * D.atDepth i j r

variable {w : ι → ℝ}

theorem mass_zero (w : ι → ℝ) (i : ι) : D.mass w i 0 = 0 :=
  sum_eq_zero fun j _ => mul_eq_zero_of_right _ <|
    le_antisymm (D.bounds i j 0 le_rfl).2 (D.bounds i j 0 le_rfl).1

theorem lower (hw : ∀ i, 0 < w i) (i : ι) (hr : 0 ≤ r) :
    w i * r ≤ D.mass w i r := by
  have h (j : ι) (_ : j ∈ univ) := mul_nonneg (hw j).le (D.bounds i j _ hr).1
  exact (congrArg (w i * ·) (D.self i _ hr).symm).trans_le (single_le_sum h (mem_univ i))

theorem upper (hw : ∀ i, 0 < w i) (i : ι) (hr : 0 ≤ r) :
    D.mass w i r ≤ (∑ j, w j) * r := by
  rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (D.bounds i j _ hr).2 (hw j).le

theorem strict (hw : ∀ i, 0 < w i) (i : ι) (hr : 0 ≤ r) (hs : r < s) :
    D.mass w i r < D.mass w i s := by
  refine sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
    (D.mono i j hr hs.le) (hw j).le) ⟨i,mem_univ _,?_⟩
  rw [D.self i _ hr,D.self i _ (hr.trans hs.le)]
  exact mul_lt_mul_of_pos_left hs (hw i)

theorem depth (hw : ∀ i, 0 < w i) (i : ι) (hx : 0 < x) :
    ∃ r, 0 ≤ r ∧ D.mass w i r = x := by
  have hr := div_nonneg hx.le (hw i).le
  have he := D.lower hw i hr
  rw [mul_div_cancel₀ _ (hw i).ne'] at he
  have h : Continuous (D.mass w i) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (D.continuous i j)
  exact (intermediate_value_Icc hr h.continuousOn
    ⟨(D.mass_zero w i).trans_le hx.le,he⟩).imp fun _ hv => ⟨hv.1.1,hv.2⟩

end Kernel

end BeyondBox.Discs
