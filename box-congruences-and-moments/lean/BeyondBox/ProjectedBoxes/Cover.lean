module

public import BeyondBox.ProjectedBoxes.Blocks
public import BeyondBox.Variance.Sums

/-!
# Harmonic summation of the large-divisor blocks
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

open Real BeyondBox.Pairs.Variance

variable {q r d : ℕ} {δ : ℝ}

private theorem pays (hr : 2 ≤ r) (hd : d ∈ Ioc r q) :
    1 ≤ (4 : ℝ) * r * ∑ n ∈ Icc r (2*q),
      if d ≤ n ∧ n ≤ d + d/(2*r) then 1 / (n : ℝ) else 0 := by
  obtain ⟨hdr,hdq⟩ := mem_Ioc.mp hd
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hl : d < (d/(2*r)+1)*(2*r) := by
    have he := Nat.mod_add_div d (2*r)
    have hm := Nat.mod_lt d (show 0 < 2*r by omega)
    rw [mul_comm (2*r)] at he
    rw [add_mul, one_mul]
    omega
  have hm : (d : ℝ) ≤ ((d/(2*r) : ℕ) + (1:ℝ)) * (2*r) := by
    exact_mod_cast hl.le
  have hk := Nat.div_le_self d (2*r)
  rw [← sum_filter]
  calc
    1 ≤ (4:ℝ)*r * ∑ _n ∈ Icc d (d + d/(2*r)), 1 / (2*(d:ℝ)) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc,
        Nat.add_assoc, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one]
      field_simp
      linarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (b := ∑ n ∈ Icc d (d + d/(2*r)), 1 / (n : ℝ))
      · apply sum_le_sum
        intro n hn
        obtain ⟨lo,hi⟩ := mem_Icc.mp hn
        exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n by omega))
          (by exact_mod_cast (show n ≤ 2*d by omega))
      · apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          obtain ⟨lo,hi⟩ := mem_Icc.mp hn
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,lo,hi⟩
        · intros; positivity

private theorem harmonic_cost (hq : 1 < q) (hr : 2 ≤ r) (hδ : 0 < δ) :
    ∑ n ∈ Icc r (2*q), 1 / (n : ℝ) ≤ 6/δ * (q:ℝ)^δ := by
  have h : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  calc
    _ ≤ H (2*q) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact seg.mpr ⟨(show 0 < r by omega).trans_le (mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩
      · intros; positivity
    _ ≤ 2*log (1 + ((2*q : ℕ) : ℝ)) := H_le _
    _ ≤ 2*log ((q:ℝ)^3) := by
      gcongr
      have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr hq') (sq_nonneg (q:ℝ))]
    _ ≤ _ := by
      rw [Real.log_pow]
      push_cast
      have H := log_natCast_le_rpow_div q hδ
      calc
        _ ≤ 2 * (3 * ((q : ℝ)^δ / δ)) := by gcongr
        _ = _ := by ring

theorem cover_bound (hq : 1 < q) (hr : 2 ≤ r) (hδ : 0 < δ) {B : ℝ} (hB : 0 ≤ B)
    (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d)
    (h : ∀ n ∈ Icc r (2*q), ∑ d ∈ cover q r n, f d ≤ B) :
    ∑ d ∈ Ioc r q, f d ≤ 4 * (r:ℝ) * (6/δ * (q:ℝ)^δ) * B := by
  calc
    _ ≤ 4 * (r:ℝ) * ∑ n ∈ Icc r (2*q), 1/(n:ℝ) * ∑ d ∈ cover q r n, f d := by
      simp_rw [cover, sum_filter, mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro d hd
      have hl := mul_le_mul_of_nonneg_right (pays hr hd) (hf d)
      rw [one_mul, mul_assoc, sum_mul, mul_sum] at hl
      simpa only [ite_mul, mul_ite, mul_zero, zero_mul, mul_assoc] using hl
    _ ≤ 4 * (r:ℝ) * ∑ n ∈ Icc r (2*q), 1/(n:ℝ) * B :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun n hn =>
        mul_le_mul_of_nonneg_left (h n hn) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (harmonic_cost hq hr hδ) (by positivity)) hB

end BeyondBox.ProjectedBoxes
