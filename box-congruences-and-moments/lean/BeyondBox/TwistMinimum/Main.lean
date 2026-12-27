module

public import BeyondBox.TwistMinimum.Local
public import BeyondBox.TwistPlanar.TailCost
public import Mathlib.Tactic.Tauto

/-!
# The primitive estimate with the true first minimum
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory BeyondBox.TwistFrames BeyondBox.TwistDirections BeyondBox.TwistAsymptotic BeyondBox.TwistPlanar BeyondBox.TwistLong
open scoped Classical

namespace BeyondBox.TwistMinimum

private theorem tail {u N : ℕ} (hu : 0 < u) {U V L : ℝ} (hU : 0 < U) (hV : 0 ≤ V)
    (hL : 0 < L) (hUN : U * L ≤ (N:ℝ)) :
    |U^2 * V / (u:ℝ)^2 * (∑ e ∈ Icc 1 N, TwistPlanar.term u e) -
      U^2 * V / (u:ℝ)^2 * primFactor u| ≤ V * (U/L) := by
  have hN : 0 < N := by exact_mod_cast (mul_pos hU hL).trans_le hUN
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ U^2 * V / (u:ℝ)^2),
    abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left (density_tail hu hN) (by positivity)).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), ← mul_div_assoc, mul_one,
    div_le_iff₀ (by positivity)]
  exact (show U^2 * V = V * (U/L) * (U*L) by field_simp).trans_le
    (mul_le_mul_of_nonneg_left hUN (by positivity))

/-- The content sum costs a divisor-weighted harmonic factor times U/L.
The deliberately extended cutoff also saves L in the Euler tail. -/
theorem primitive (A B : ℤ) {η U L : ℝ} (hη : 0 < η) (hη' : η < 1) (hU : 0 < U)
    {d g u a : ℕ} (hd : 0 < d) (hg : 0 < g) (hu : 0 < u) (hL : 1 ≤ L)
    (hLu : L ≤ (u:ℝ)) (hc : d.Coprime g) (hm : d*g = u^2)
    (hmin : ∀ v, lat d g a v → v ≠ 0 → L ≤ H v) :
    let V := volume.real (realWindow (realQ A B) η)
    let N := ⌈U * L / η⌉₊
    |(((points A B η U d g a).filter VPrim).card:ℝ) - U^2 * V / (u:ℝ)^2 * primFactor u| ≤
      ((216/η + V) * (∑ e ∈ Icc 1 N, weight u e) + V) * (U/L) := by
  let V := volume.real (realWindow (realQ A B) η)
  let N := ⌈U * L / η⌉₊
  have hp := zero_lt_one.trans_le hL
  have hn : U/η ≤ (N:ℝ) := (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right hU.le hL) hη.le).trans (Nat.le_ceil _)
  have hcut : U * L ≤ (N:ℝ) :=
    ((le_div_iff₀ hη).mpr (mul_le_of_le_one_right (by positivity) hη'.le)).trans
      (Nat.le_ceil _)
  dsimp only
  rw [content_sum A B hd hg hn a, add_mul]
  refine (abs_sub_le _ (U^2 * V / (u:ℝ)^2 * ∑ e ∈ Icc 1 N, TwistPlanar.term u e) _).trans
    (add_le_add ?_ (tail hu hU measureReal_nonneg hp hcut))
  rw [mul_sum, ← sum_sub_distrib, mul_sum, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e he
  exact (local_error A B hη hη' hU hp hLu hd hg (mem_Icc.mp he).1 hc hm hmin).trans_eq
    (by ring)

/-- Long-range planar input, with both signs, for every projective root. -/
theorem planar (A B : ℤ) : TwistMinimum.Planar A B := by
  intro η hη hη'
  filter_upwards [weight_eventually hη (volume.real (realWindow (realQ A B) η))
    measureReal_nonneg] with X hx
  intro u r hr hu U hU hux S hS
  have h₁ := Nat.pos_of_dvd_of_pos hr.2.1 hr.1
  have h₂ := Nat.div_pos (Nat.le_of_dvd hr.1 hr.2.1) h₁
  have hd : 0 < r.1^2 := pow_pos h₁ _
  have hg : 0 < (u/r.1)^2 := pow_pos h₂ _
  have hm : r.1^2 * (u/r.1)^2 = u^2 := by rw [← mul_pow, Nat.mul_div_cancel' hr.2.1]
  have hc : (r.1^2).Coprime ((u/r.1)^2) := (hr.2.2.1.pow_left _).pow_right _
  have hset : S = (points A B η U (r.1^2) ((u/r.1)^2) r.2).filter VPrim := by
    ext v
    rw [hS, mem_filter, points_mem hd hg]
    simp only [RealBox, H, Span, lat, win, Set.mem_ofPred_eq, emb_Q, max_le_iff, Nat.cast_pow]
    simp only [emb]
    tauto
  rw [hset]
  have hmin (v) (hv : lat (r.1^2) ((u/r.1)^2) r.2 v) (hne : v ≠ 0) :
      lam u r ≤ H v := by
    apply lam_lower hr _ hne
    simpa only [Span, lat, Nat.cast_pow] using hv
  have hl := TwistLong.one_le hr.1 hr
  have hlu := lam_upper hr
  have hl' := zero_lt_one.trans_le hl
  have h := primitive A B hη hη' hU hd hg hr.1 hl hlu hc hm hmin
  refine h.trans ((mul_le_mul_of_nonneg_right
    (hx u hr.1 hu U (lam u r) hU hux hl' hlu) (by positivity)).trans ?_)
  have xp : 0 < X := hU.trans_le hux
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

end BeyondBox.TwistMinimum
