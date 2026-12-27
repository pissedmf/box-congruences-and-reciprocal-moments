module

public import BeyondBox.CrossBase.Main

/-!
# Dyadic scales above the determinant transition
-/

@[expose] public section

noncomputable section

open Filter Real BeyondBox.CrossBase BeyondBox.TwistAsymptotic
open scoped Classical

namespace BeyondBox.CrossScale


private theorem exp_pow (x : ℝ) (n : ℕ) : exp x ^ n = exp ((n : ℝ) * x) := by
  rw [← Real.exp_nsmul, nsmul_eq_mul]

/-- The integer powers in the crossing estimates measure units of one thousandth
of the first dyadic logarithm. The inequalities absorb a fixed rescaling of X. -/
private theorem make_scale {L M Y D T : ℝ} (hy : 0 < Y) (hl : Y / 2 ≤ L)
    (hu : L ≤ 0.5004 * Y) (hm : 0.002 * L ≤ M) (hn : M ≤ 0.004 * L)
    (hd : 0.9995 * Y ≤ D) (he : D ≤ 1.0005 * Y) (ht : T ≤ exp (Y / 2000)) :
    ∃ s : Scale, T ≤ s.t ∧ s.H = exp L ∧ s.J = exp M ∧
      s.R ^ 2 * exp D = s.H ^ 3 * s.J ∧ Y / 5 ≤ log s.R := by
  let s : Scale := {
    t := exp (L / 1000)
    W := exp ((L - M) / 2)
    J := exp M
    R := exp ((3 * L + M - D) / 2)
    start := Real.one_le_exp_iff.mpr (by linarith)
    w := by rw [exp_pow, Real.exp_le_exp, Nat.cast_ofNat]; linarith
    wle := by rw [exp_pow, Real.exp_le_exp, Nat.cast_ofNat]; linarith
    j := by rw [exp_pow, Real.exp_le_exp, Nat.cast_ofNat]; linarith
    jle := by rw [exp_pow, Real.exp_le_exp, Nat.cast_ofNat]; linarith
    r := by rw [exp_pow, Real.exp_le_exp, Nat.cast_ofNat]; linarith
    rle := by
      simp only [exp_pow, Real.exp_le_exp, Nat.cast_ofNat]
      linarith
    denominator := by
      simp only [exp_pow, Nat.cast_ofNat, ← Real.exp_add]
      congr 1
      ring }
  have hH : s.H = exp L := by
    change exp (L / 1000) ^ 1000 = exp L
    rw [exp_pow, Nat.cast_ofNat]
    congr 1
    ring
  refine ⟨s, ht.trans (Real.exp_le_exp.mpr (by linarith)),
    hH, rfl, ?_, ?_⟩
  · rw [hH]
    change exp ((3 * L + M - D) / 2) ^ 2 * exp D = exp L ^ 3 * exp M
    simp only [exp_pow, Nat.cast_ofNat, ← Real.exp_add]
    congr 1
    ring
  · change Y / 5 ≤ log (exp ((3 * L + M - D) / 2))
    rw [Real.log_exp]
    linarith

/-- Choose a fixed interior height interval. For any lower cutoff T and fixed
positive c, every dyadic pair in that interval eventually supplies a scale. -/
theorem scales {α₁ α₂ c : ℝ} (h₁ : 1 / 8 ≤ α₁) (h₁₂ : α₁ < α₂)
    (h₂ : α₂ ≤ 0.1252) (hc : 0 < c) :
    ∃ a b : ℝ, 1 / 4 + 2 * α₁ < a ∧ a < b ∧ b < 1 / 4 + 2 * α₂ ∧
      ∀ T : ℝ, ∀ᶠ X in atTop, ∀ p ∈ transitionPairs a b X,
        ∃ s : Scale, T ≤ s.t ∧ s.H = 2 ^ p.1 ∧ s.J = 2 ^ p.2 ∧
          s.R ^ 2 * (c * X) = s.H ^ 3 * s.J ∧ log X / 5 ≤ log s.R := by
  obtain ⟨a, ha, ha'⟩ := exists_between (show 1 / 4 + 2 * α₁ < 1 / 4 + 2 * α₂ by linarith)
  obtain ⟨b, hab, hb⟩ := exists_between ha'
  refine ⟨a, b, ha, hab, hb, ?_⟩
  intro T
  have hT : Tendsto (fun X : ℝ => exp (log X / 2000)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num))
  filter_upwards [eventually_gt_atTop (1 : ℝ), hT.eventually_ge_atTop T,
    Real.tendsto_log_atTop.eventually_ge_atTop (2000 * |log c|)] with X hx ht hd
  intro p hp
  have hy := Real.log_pos hx
  have htwo : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨hl, hu⟩ := window_logs (by linarith) hx hp
  have hl' : log X / 2 ≤ p.1 * log 2 := by
    linarith [mul_le_mul_of_nonneg_right (show 1 / 2 ≤ a by linarith) hy.le]
  have hu' : p.1 * log 2 ≤ 0.5004 * log X :=
    hu.trans (mul_le_mul_of_nonneg_right (by linarith) hy.le)
  have hp' : 0 < (p.1 : ℝ) := pos_of_mul_pos_left (by linarith : 0 < p.1 * log 2) htwo.le
  obtain ⟨hm, hn⟩ := window_location (by norm_num) hp' (Finset.mem_sigma.mp hp).2
  have hd' : log (c * X) = log c + log X :=
    Real.log_mul hc.ne' (by linarith)
  have hs := make_scale (M := (p.2 : ℝ) * log 2) (D := log (c * X)) hy hl' hu'
    (by linarith [mul_le_mul_of_nonneg_right hm.le htwo.le])
    (by linarith [mul_le_mul_of_nonneg_right hn htwo.le])
    (by linarith [neg_le_abs (log c)]) (by linarith [le_abs_self (log c)]) ht
  rw [Real.exp_log (mul_pos hc (by linarith)), ← exp_pow, ← exp_pow,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hs
  exact hs

end BeyondBox.CrossScale
