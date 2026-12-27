module

public import BeyondBox.TwistPlanar.Crowd
public import BeyondBox.TwistPlanar.Content
public import BeyondBox.TwistPlanar.TailCost
public import Mathlib.Tactic.Tauto

/-!
# Primitive quartic-shell discrepancy in every projective root lattice
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory BeyondBox.TwistFrames BeyondBox.TwistAsymptotic BeyondBox.TwistDirections
open scoped Classical

namespace BeyondBox.TwistPlanar

private theorem index_red {d g u : ℕ} (hc : d.Coprime g) (hm : d*g = u^2) (e : ℕ) :
    (red d e:ℝ) * (red g e:ℝ) * (Nat.gcd (u^2) e:ℝ) = (u:ℝ)^2 := by
  have h : red d e * red g e * Nat.gcd (u^2) e = u^2 := by
    rw [← hm, Nat.gcd_comm, gcd_product hc e, Nat.gcd_comm e d, Nat.gcd_comm e g,
      mul_mul_mul_comm, red, red, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  exact_mod_cast h

private theorem local_error (A B : ℤ) {η U : ℝ} (hη : 0 < η) (hU : 0 < U)
    {d g u e : ℕ} (hd : 0 < d) (hg : 0 < g) (hu : 0 < u) (he : 0 < e)
    (hc : d.Coprime g) (hm : d*g = u^2) (a : ℕ) :
    |mob e * ((points A B η (U/e) (red d e) (red g e) a).card:ℝ) -
      U^2 * volume.real (realWindow (realQ A B) η) / (u:ℝ)^2 * term u e| ≤
      20 * (1 + 2 * (U/(e:ℝ)/η)) := by
  have hd' := red_pos hd e
  have hg' := red_pos hg e
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  let V := volume.real (realWindow (realQ A B) η)
  have ht : U^2 * V / (u:ℝ)^2 * term u e =
      mob e * ((U/(e:ℝ))^2 * V / ((red d e:ℝ) * (red g e:ℝ))) := by
    have hp : 0 < Nat.gcd (u^2) e := Nat.gcd_pos_of_pos_right _ he
    rw [term, ← index_red hc hm e]
    field_simp
  rw [ht, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_mob_le e)).trans
    (raw_discrepancy A B hη (div_pos hU he') hd' hg' a)

/-- No restriction on the modulus size is needed for this estimate. -/
theorem primitive_discrepancy (A B : ℤ) {η U : ℝ} (hη : 0 < η) (hη' : η < 1) (hU : 0 < U)
    {d g u : ℕ} (hd : 0 < d) (hg : 0 < g) (hu : 0 < u)
    (hc : d.Coprime g) (hm : d*g = u^2) (a : ℕ)
    {N : ℕ} (hN : U/η ≤ (N:ℝ)) :
    |(((points A B η U d g a).filter VPrim).card:ℝ) -
      U^2 * volume.real (realWindow (realQ A B) η) / (u:ℝ)^2 * primFactor u| ≤
      (∑ e ∈ Icc 1 N, 20 * (1 + 2 * (U/(e:ℝ)/η))) +
      U * volume.real (realWindow (realQ A B) η) := by
  have hUN : U ≤ (N:ℝ) := ((le_div_iff₀ hη).mpr (mul_le_of_le_one_right hU.le hη'.le)).trans hN
  let V := volume.real (realWindow (realQ A B) η)
  rw [content_sum A B hd hg hN a]
  refine (abs_sub_le _ (U^2 * V / (u:ℝ)^2 * ∑ e ∈ Icc 1 N, term u e) _).trans
    (add_le_add ?_ (normalized_tail hu hU measureReal_nonneg hUN))
  rw [mul_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he =>
    local_error A B hη hU hd hg hu (mem_Icc.mp he).1 hc hm a)

/-- The short-branch estimate on the exact lattices, angular window
and primitive density used by the one-point argument. -/
theorem planar (A B : ℤ) : Planar A B := by
  intro η hη hη'
  filter_upwards [cost_eventually hη hη' (volume.real (realWindow (realQ A B) η))]
    with X hx
  intro u r hr _ U hU hux S hS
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
  have hp := div_pos hU hη
  exact (primitive_discrepancy A B hη hη' hU hd hg hr.1 hc hm r.2 (Nat.le_ceil _)).trans
    (hx U hU hux _ (Nat.ceil_pos.mpr hp) (Nat.ceil_lt_add_one hp.le).le)

end BeyondBox.TwistPlanar
