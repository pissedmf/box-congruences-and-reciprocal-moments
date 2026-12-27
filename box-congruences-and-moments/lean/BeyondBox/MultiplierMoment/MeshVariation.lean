module

public import BeyondBox.MultiplierMoment.Nodes
public import BeyondBox.MultiplierMoment.Fejer
public import BeyondBox.MultiplierMoment.Oscillation

/-!
# From sampled twisted sums to variation on disjoint integer intervals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment


variable {U W H : ℕ} [NeZero U] {θ : ℤ → ℝ} {δ B : ℝ}
    {J : Finset ℤ} {s : Finset ℕ} {A : ℕ → Finset ℤ} {a : ℤ → ℂ}

theorem pixel_mass (U : ℕ) [NeZero U] (hn : Nodes W θ δ) (hJ : Interval J)
    (hj : J ⊆ initial W) {n : ℤ} (hn' : n ∈ initial W) :
    |(∑ z ∈ pixel U θ δ J, kernel U (θ n) (z.toNat - 1)) - if n ∈ J then 1 else 0| ≤
      δ⁻¹ ^ 2 / U := by
  have hp := NeZero.pos U
  let g (z : ℤ) := kernel U (θ n) (z.toNat - 1)
  have he : (if n ∈ J then (1 : ℝ) else 0) =
      ∑ z ∈ initial U, if n ∈ J then g z else 0 := by
    by_cases h : n ∈ J <;> simp [h, g, kernel_sum]
  have hs : pixel U θ δ J ⊆ initial U := filter_subset _ _
  have he' : ∑ z ∈ pixel U θ δ J, g z =
      ∑ z ∈ initial U, if z ∈ pixel U θ δ J then g z else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]
  change |(∑ z ∈ pixel U θ δ J, g z) - _| ≤ _
  rw [he, he', ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => δ⁻¹ ^ 2 / (U : ℝ)^2) fun z hz => ?_).trans_eq ?_
  · by_cases hh : |point U z - θ n| < δ
    · simp only [pixel_mem hn hJ hj hz hn' hh, sub_self, abs_zero]
      positivity
    have hr := hn.range n hn'
    have hz' := mem_initial.mp hz
    have h1 : 0 ≤ point U z := by unfold point; positivity
    have h2 : point U z ≤ 1 := (div_le_one (by positivity : 0 < (U : ℝ))).mpr
      (Nat.cast_le.mpr (by omega))
    have h3 : |point U z - θ n| ≤ 1 - δ := abs_le.mpr ⟨by linarith, by linarith⟩
    have h4 : g z ≤ δ⁻¹ ^ 2 / (U : ℝ)^2 := kernel_tail (le_of_not_gt hh) h3 hn.pos
    have h5 : 0 ≤ g z := kernel_nonneg _ _ _
    split <;> split <;> simp only [sub_self, abs_zero, zero_sub, sub_zero, abs_neg, abs_of_nonneg h5]
      <;> first | exact h4 | positivity
  rw [sum_const, nsmul_eq_mul, card_initial]
  field_simp

theorem feed_error (U : ℕ) [NeZero U] (hn : Nodes W θ δ)
    (ha : ∀ n ∈ initial W, ‖a n‖ ≤ 1) (hJ : Interval J) (hj : J ⊆ initial W) :
    ‖(∑ z ∈ pixel U θ δ J, feed U (initial W) a θ (z.toNat - 1)) - ∑ n ∈ J, a n‖ ≤
      W * (δ⁻¹ ^ 2 / U) := by
  have he : ∑ n ∈ J, a n = ∑ n ∈ initial W, if n ∈ J then a n else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hj]
  unfold feed
  rw [sum_comm, he, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [show (W : ℝ) * (δ⁻¹ ^ 2 / U) = ∑ _n ∈ initial W, δ⁻¹ ^ 2 / U by
    rw [sum_const, card_initial, nsmul_eq_mul]]
  refine sum_le_sum fun n hn' => ?_
  have h1 : (if n ∈ J then a n else 0) =
      a n * Complex.ofReal (if n ∈ J then 1 else 0) := by split <;> simp
  rw [h1, ← mul_sum, ← Complex.ofReal_sum, ← mul_sub, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha n hn')).trans (pixel_mass U hn hJ hj hn')

theorem feed_bound (hn : Nodes W θ δ) (h : Family W s A) (hu : U < 2 ^ H) (hb : 0 ≤ B)
    (ht : ∀ m ∈ range U, ∀ k ∈ range U,
      ‖∑ n ∈ initial W, a n * phase (((m : ℝ) - k) * θ n)‖ ≤ B) :
    ∑ i ∈ s, ‖∑ z ∈ pixel U θ δ (A i), feed U (initial W) a θ (z.toNat - 1)‖ ^ 2 ≤
      128 * ((H : ℝ) + 1)^2 * B^2 := by
  have hp := NeZero.pos U
  let v := fourierCoeff U (initial W) a θ
  have hv (k : ℕ) (_ : k ∈ range U) : ‖v k‖ ≤ U * B := by
    refine (norm_sum_le _ _).trans ?_
    exact (sum_le_sum (fun m hm => ht m hm _ (mem_range.mpr (ZMod.val_lt _)))).trans_eq
      (by rw [sum_const, card_range, nsmul_eq_mul])
  have he (I : Finset ℤ) :
      (U : ℝ)^4 * ‖∑ z ∈ I, feed U (initial W) a θ (z.toNat - 1)‖ ^ 2 =
        ‖blockSignal U (range U) v I‖ ^ 2 := by
    have h1 : (U : ℂ)^2 * (∑ z ∈ I, feed U (initial W) a θ (z.toNat - 1)) =
        blockSignal U (range U) v I := by
      rw [mul_sum]
      exact sum_congr rfl fun z _ => feed_expand _ _ _ _ _
    rw [← h1, norm_mul, norm_pow, Complex.norm_natCast, mul_pow, ← pow_mul]
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < (U : ℝ)^4), mul_sum]
  simp_rw [he]
  exact (signal_bound (h.pixel hn U) hu (by positivity) hv).trans_eq (by ring)

theorem mesh_variation (hn : Nodes W θ δ) (h : Family W s A) (hu : U < 2 ^ H)
    (hδ : W * δ⁻¹ ^ 2 ≤ U) (hb : 0 ≤ B)
    (ha : ∀ n ∈ initial W, ‖a n‖ ≤ 1)
    (ht : ∀ m ∈ range U, ∀ k ∈ range U,
      ‖∑ n ∈ initial W, a n * phase (((m : ℝ) - k) * θ n)‖ ≤ B) :
    ∑ i ∈ s, ‖∑ n ∈ A i, a n‖ ^ 2 ≤
      256 * ((H : ℝ) + 1)^2 * B^2 + 2 * W := by
  have hp := NeZero.pos U
  let g (i : ℕ) := ∑ z ∈ pixel U θ δ (A i), feed U (initial W) a θ (z.toNat - 1)
  have hh (i) (hi : i ∈ s) : ‖∑ n ∈ A i, a n‖ ^ 2 ≤
      2 * ‖g i‖ ^ 2 + 2 * (A i).card := by
    by_cases he : A i = ∅
    · rw [he, sum_empty, norm_zero, zero_pow (by decide : 2 ≠ 0)]; positivity
    have hc : (1 : ℝ) ≤ (A i).card := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp he)
    have h1 := feed_error U hn ha (h.valid i hi) (h.inside i hi)
    have h2 : ‖(∑ n ∈ A i, a n) - g i‖ ≤ 1 := by
      rw [norm_sub_rev]
      refine h1.trans ?_
      rw [← mul_div_assoc, div_le_one (by positivity)]
      exact hδ
    have h3 := norm_le_norm_sub_add (∑ n ∈ A i, a n) (g i)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (h3.trans (add_le_add_left h2 _)) 2
    nlinarith [sq_nonneg (‖g i‖ - 1)]
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum]
  exact add_le_add ((mul_le_mul_of_nonneg_left (feed_bound hn h hu hb ht)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.total) (by norm_num))

end BeyondBox.MultiplierMoment
