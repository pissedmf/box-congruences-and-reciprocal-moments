module

public import BeyondBox.ProjectedBoxes.Inversion
public import BeyondBox.ProjectedBoxes.Medians
public import BeyondBox.ProjectedBoxes.Cover

/-!
# Assembling the three divisor ranges
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

open Real
open scoped ArithmeticFunction.Moebius

variable {q t r : ℕ} {a : ZMod q} {I J : Band} {δ C A : ℝ}

def mainTerm (q : ℕ) (I J : Band) : ℝ :=
  6 * area I J / (π^2 * q) * correction q

theorem mainTerm_eq (q : ℕ) [NeZero q] (I J : Band) :
    mainTerm q I J = baseline q I J * ∑' d, coeff q d := by
  rw [mainTerm, show 6 * area I J / (π^2 * q) * correction q =
    area I J / q * (6 / π^2 * correction q) by ring, ← density, baseline]
  ring

private theorem short_sum (hc : Completion δ C) (hC : 0 ≤ C) (hq : 1 < q)
    (ha : IsUnit a) (hI : I.top ≤ q) (hJ : J.top ≤ q) (ht : 0 < t) :
    |∑ d ∈ Ioc 0 t, (μ d : ℝ) * mass a I J d - mainTerm q I J| ≤
      t * (C * (q : ℝ)^δ * √q + 2) + area I J / q / t := by
  have : NeZero q := ⟨by omega⟩
  rw [mainTerm_eq]
  apply (abs_sub_le _ (baseline q I J * ∑ d ∈ Ioc 0 t, coeff q d) _).trans
  apply add_le_add
  · rw [mul_sum, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun d hd => short_error hc hC hq ha hI hJ (mem_Ioc.mp hd).1).trans
    rw [sum_const, nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  · rw [← mul_sub, abs_mul, abs_of_nonneg (baseline_nn _ _ _),
      div_eq_mul_inv (area I J / q)]
    exact mul_le_mul (baseline_le (by omega) I J) (coeff_tail q ht)
      (abs_nonneg _) (div_nonneg (area_nn _ _) (Nat.cast_nonneg _))

private theorem abs_rows (a : ZMod q) (I J : Band) (s : Finset ℕ) :
    |∑ d ∈ s, (μ d : ℝ) * mass a I J d| ≤ ∑ d ∈ s, mass a I J d := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d _ => ?_
  rw [abs_mul, abs_of_nonneg (mass_nn _ _ _ _)]
  exact mul_le_of_le_one_left (mass_nn _ _ _ _) (abs_mu d)

/-- A finite inequality before choosing the two cutoffs. -/
theorem three_ranges (hc : Completion δ C) (hC : 0 ≤ C)
    (hb : Boxes δ A) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hq : 1 < q) (ha : IsUnit a) (hI : I.top ≤ q) (hJ : J.top ≤ q)
    (ht : 0 < t) (htr : t ≤ r) (hrq : r ≤ q) (hr : 2 ≤ r) (hqr : q ≤ r^2) :
    |(visible a I J : ℝ) - mainTerm q I J| ≤
      t * (C * (q : ℝ)^δ * √q + 2) + area I J / q / t +
      A * (q : ℝ)^(3*δ) * (2 * r + area I J / q / t) +
      4 * (r:ℝ) * (6/δ * (q:ℝ)^δ) * (A * (q:ℝ)^(3*δ) * 16) := by
  rw [visible_eq a hI, ← sum_Ioc_consecutive _ (Nat.zero_le r) hrq,
    ← sum_Ioc_consecutive _ (Nat.zero_le t) htr, add_sub_right_comm, add_sub_right_comm]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact (abs_add_le _ _).trans (add_le_add (short_sum hc hC hq ha hI hJ ht)
      ((abs_rows a I J _).trans (middle_count hb hA hδ.le hq ha hI hJ ht htr)))
  · exact (abs_rows a I J _).trans (cover_bound hq hr hδ (by positivity)
      _ (mass_nn a I J) (fun _ hn => large_block hb hA hδ.le hq ha hI hJ hr hqr hn))

end BeyondBox.ProjectedBoxes
