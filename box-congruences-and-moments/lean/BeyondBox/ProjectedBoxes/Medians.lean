module

public import BeyondBox.ProjectedBoxes.Boxes
public import BeyondBox.ProjectedBoxes.Short
public import Mathlib.Analysis.PSeries

/-!
# The main-term tail and the middle range
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

open Real Filter
open scoped Topology ArithmeticFunction.Moebius

variable {q r t d : ℕ} {I J : Band} {A δ : ℝ} {a : ZMod q}

theorem inv_tail (ht : 0 < t) (htr : t ≤ r) :
    ∑ d ∈ Ioc t r, ((d : ℝ)^2)⁻¹ ≤ (t : ℝ)⁻¹ :=
  (sum_Ioc_inv_sq_le_sub ht.ne' htr).trans (sub_le_self _ (by positivity))

theorem coeff_tail (q : ℕ) (ht : 0 < t) :
    |∑ d ∈ Ioc 0 t, coeff q d - ∑' d, coeff q d| ≤ (t : ℝ)⁻¹ := by
  have he (r : ℕ) : ∑ d ∈ range (r+1), coeff q d = ∑ d ∈ Ioc 0 r, coeff q d := by
    rw [show range (r+1) = insert 0 (Ioc 0 r) by
      ext i; rw [mem_range, mem_insert, mem_Ioc]; omega, sum_insert (by simp)]
    simp [coeff]
  have hlim : Tendsto (fun r => ∑ d ∈ Ioc 0 r, coeff q d) atTop (𝓝 (∑' d, coeff q d)) := by
    simp_rw [← he]
    exact (tendsto_add_atTop_iff_nat 1).mpr (summable_coeff q).hasSum.tendsto_sum_nat
  apply le_of_tendsto (tendsto_const_nhds.sub hlim).abs
  filter_upwards [eventually_ge_atTop t] with n hn
  rw [← sum_Ioc_consecutive _ (Nat.zero_le t) hn, show ∀ x y : ℝ, x - (x + y) = -y by intros; ring, abs_neg]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun d _ => abs_coeff q d).trans (inv_tail ht hn))

private theorem middle_single (hb : Boxes δ A) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hq : 1 < q) (ha : IsUnit a) (hI : I.top ≤ q) (hJ : J.top ≤ q) (hd : 0 < d) :
    mass a I J d ≤ A * (q : ℝ)^(3*δ) *
      (2 + area I J / q * ((d : ℝ)^2)⁻¹) := by
  let D : Band := ⟨d - 1, 1⟩
  have hs : Supported a I J {d} D (I.quot d) (J.quot d) := by
    intro x hx z hz
    obtain rfl := mem_singleton.mp hx
    exact ⟨Band.mem.mpr (by unfold D Band.top; dsimp; omega), (mem_row.mp hz).1⟩
  have hb' := block_count hb hA hδ hq ha hs hq.le
    ((I.quot d).le_top.trans (by rw [Band.quot_top]; exact (Nat.div_le_self _ _).trans hI))
    ((J.quot d).le_top.trans (by rw [Band.quot_top]; exact (Nat.div_le_self _ _).trans hJ))
  rw [sum_singleton, show D.len = 1 by rfl, Nat.cast_one, one_pow, one_mul] at hb'
  apply hb'.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply max_le
  · have := area_nn I J
    exact le_trans (by norm_num : (1:ℝ) ≤ 2) (le_add_of_nonneg_right (by positivity))
  · have h : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    apply (div_le_iff₀ h).mpr
    rw [show (2 + area I J / q * ((d : ℝ)^2)⁻¹) * q =
      2 * q + area I J / (d : ℝ)^2 by field_simp]
    exact (sub_le_iff_le_add.mp (abs_le.mp (quot_area hI hJ hd)).2)

theorem middle_count (hb : Boxes δ A) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hq : 1 < q) (ha : IsUnit a) (hI : I.top ≤ q) (hJ : J.top ≤ q)
    (ht : 0 < t) (htr : t ≤ r) :
    ∑ d ∈ Ioc t r, mass a I J d ≤
      A * (q : ℝ)^(3*δ) * (2 * r + area I J / q / t) := by
  apply (sum_le_sum fun d hd => middle_single hb hA hδ hq ha hI hJ
    (ht.trans (mem_Ioc.mp hd).1)).trans
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc,
    ← mul_sum, div_eq_mul_inv (area I J / q), mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num))
    (mul_le_mul_of_nonneg_left (inv_tail ht htr)
      (div_nonneg (area_nn I J) (Nat.cast_nonneg _)))) (by positivity)

end BeyondBox.ProjectedBoxes
