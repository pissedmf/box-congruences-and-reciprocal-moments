module

public import BeyondBox.Scalar
public import BoxMoments.Moments.Bilinear

/-!
# The reciprocal bilinear saving on two structured sets

No interval hypothesis is needed in the analytic argument. The hypotheses
allow different cardinalities, moments, comparison constants and cutoffs.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Bilinear

namespace BeyondBox

variable {p r s K L : ℕ} [Fact p.Prime] {X Y : Finset ℤ} {C D : ℝ}

/-- A comparison for the entire grid is only used at p greater than the
number of copies. The set itself must have no repeated residues. -/
structure Input (p r K : ℕ) (X : Finset ℤ) (C : ℝ) : Prop where
  units : ∀ x ∈ X, IsUnit (x : ZMod p)
  inj : Set.InjOn (fun x : ℤ => (x : ZMod p)) X
  comparison : r < p → MultiBound p (fun _ : Fin r => X) K C
  one_le : 1 ≤ C

theorem Input.moment (h : Input p r K X C) (hr : 0 < r) (hx : p ≤ X.card ^ r)
    (c : ZMod p) (hc : IsUnit c) (w : ℤ → ℂ) :
    evenMoment r (wave X (reciprocal c) w) ≤
      (colourCost r * C / p) * ((X.card : ℝ) * mass X w) ^ r := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hv : (p : ℝ) ≤ (X.card : ℝ)^r := by exact_mod_cast hx
  refine (reciprocal_moment hr h.units h.inj h.comparison h.one_le c hc w).trans_eq ?_
  rw [Repeated.cost, max_eq_right ((one_le_div hp).mpr hv), mul_pow]
  ring

theorem colourCost_nonneg (k : ℕ) : 0 ≤ colourCost k := by
  unfold colourCost
  positivity

theorem bilinear_power (hX : Input p r K X C) (hY : Input p s L Y D)
    (hr : 0 < r) (hs : 0 < s) (hx : p ≤ X.card ^ r) (hy : p ≤ Y.card ^ s)
    (c : ZMod p) (hc : IsUnit c) (w v : ℤ → ℂ) :
    ‖inverseSum X Y c w v‖ ^ (r*s*2) ≤
    denominator X Y X.card Y.card w v ^ (r*s*2) *
      (colourCost r * C * (colourCost s * D) / p) := by
  obtain ⟨v', hv, ht⟩ := amplified X Y (reciprocal (1 : ZMod p)) (reciprocal c) w v hr hs
  have hm₁ := hX.moment hr hx 1 isUnit_one (absolute w)
  have hm₂ := hY.moment hs hy c hc v'
  rw [mass_absolute] at hm₁
  rw [show mass Y v' = mass Y v by simp only [mass, hv]] at hm₂
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hw0 := mass_nonneg X w
  have hv0 := mass_nonneg Y v
  have hC := zero_le_one.trans hX.one_le
  have hf := colourCost_nonneg r
  have ht₁ := pow_le_pow_left₀ (sq_nonneg _) (oneNorm_sq X w) r
  have ht₂ := pow_le_pow_left₀ (sq_nonneg _) (oneNorm_sq Y v) (r-1)
  have ht₃ := pow_le_pow_left₀ (by positivity) ht₁ (s-1)
  have ht₄ := pow_le_pow_left₀ (by positivity) ht₂ s
  have hn : 0 ≤ evenMoment s (wave Y (reciprocal c) v') := by unfold evenMoment; positivity
  have hn' : 0 ≤ evenMoment r (wave X (reciprocal (1 : ZMod p)) (absolute w)) := by
    unfold evenMoment
    positivity
  have hmul := mul_le_mul hm₁ (mul_le_mul_of_nonneg_left hm₂ hp.le) (by positivity) (by positivity)
  have hu := mul_le_mul ht₃ hmul (by positivity) (by positivity)
  refine ht.trans ((mul_le_mul ht₄ hu (by positivity) (by positivity)).trans_eq ?_)
  rw [simplify_powers _ _ _ _ _ hr hs, mul_comm (r*s) 2,
    pow_mul (denominator X Y X.card Y.card w v) 2, denominator_sq]
  field_simp

/-- The finite form of §2.4, including the case of zero weights. -/
theorem bilinear_saving (hX : Input p r K X C) (hY : Input p s L Y D)
    (hr : 0 < r) (hs : 0 < s) (hx : p ≤ X.card ^ r) (hy : p ≤ Y.card ^ s)
    (c : ZMod p) (hc : IsUnit c) (w v : ℤ → ℂ) :
    ‖inverseSum X Y c w v‖ ≤ denominator X Y X.card Y.card w v *
      (colourCost r * C * (colourCost s * D) / p) ^ (((r*s*2 : ℕ) : ℝ)⁻¹) := by
  have hpow := bilinear_power hX hY hr hs hx hy c hc w v
  have ht : 0 < ((r*s*2 : ℕ) : ℝ) := by positivity
  have hd : 0 ≤ denominator X Y X.card Y.card w v := by
    have := twoNorm_nonneg X w
    have := twoNorm_nonneg Y v
    unfold denominator
    positivity
  have hC := zero_le_one.trans hX.one_le
  have hD := zero_le_one.trans hY.one_le
  have hf := colourCost_nonneg r
  have hg := colourCost_nonneg s
  have h := Real.rpow_le_rpow (by positivity) hpow (inv_pos.mpr ht).le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    Real.rpow_rpow_inv (norm_nonneg _) ht.ne', ← Real.rpow_natCast,
    Real.rpow_rpow_inv hd ht.ne'] at h
  exact h

end BeyondBox
