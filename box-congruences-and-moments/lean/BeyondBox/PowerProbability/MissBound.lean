module

public import BeyondBox.PowerProbability.Iteration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential probability of missing a target
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

private theorem exponential_loss {D L J : ℕ} {w Y g : ℝ}
    (hD : 1 < D) (hw : 0 < w) (hL : w * L ≤ 2)
    (hY : 0 < Y) (hJ : Y < ((D : ℝ)^L)^(J+1)) (hg : 0 < g) (hg' : g ≤ 1) :
    (1 - g)^J ≤ Real.exp g * Real.exp (-(g / (2 * Real.log D)) * w * Real.log Y) := by
  have hd := Real.log_pos (by exact_mod_cast hD : 1 < (D : ℝ))
  have h := Real.log_lt_log hY hJ
  rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at h
  have hwY : w * Real.log Y ≤ ((J : ℝ) + 1) * (2 * Real.log D) := by
    calc
      _ ≤ w * ((↑J + 1) * (↑L * Real.log D)) := mul_le_mul_of_nonneg_left h.le hw.le
      _ = ((J : ℝ) + 1) * ((w * L) * Real.log D) := by ring
      _ ≤ _ := by gcongr
  have hbase : 1 - g ≤ Real.exp (-g) := by linarith [Real.add_one_le_exp (-g)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hg') hbase J).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  field_simp
  linarith only [hwY]

/-- Exponential miss estimate, with `w` the positive real `d`th root of
the radius and `d` the number of primes other than the filling prime. -/
theorem miss_bound {s : Finset ℕ} {r : ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (hs' : s.Nonempty) (hr : Nat.Prime r) (hr' : r ∉ s) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (Y w : ℝ) (_ : 1 ≤ Y) (_ : 0 < w) (_ : w ≤ 1)
      (γ : UnitAddCircle), volume.real (miss (insert r s : Finset ℕ) r Y γ (w^s.card)) ≤
        C * Real.exp (-a * w * Real.log Y) := by
  obtain ⟨D, hD, hDS, hc, hmesh⟩ := mesh_base hs hs' hr hr'
  let g := gain (insert r s)
  have hg := gain_pos (insert r s)
  have hd : 1 < (D : ℝ) := by exact_mod_cast hD
  have hd' := Real.log_pos hd
  refine ⟨g / (2 * Real.log D), Real.exp g, div_pos hg (by positivity), Real.exp_pos _, ?_⟩
  intro Y w hY hw hw' γ
  let L := ⌈w⁻¹⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have h₁ : 1 ≤ (L : ℝ) * w := by
    rw [← div_le_iff₀ hw, one_div]
    exact Nat.le_ceil _
  have h₂ : w * L ≤ 2 := by
    have h : (L : ℝ) < w⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    have ht := mul_lt_mul_of_pos_left h hw
    rw [mul_add, mul_inv_cancel₀ hw.ne', mul_one] at ht
    linarith
  obtain ⟨J, hJ, hJ'⟩ := exists_nat_pow_near hY (one_lt_pow₀ hd hL.ne')
  refine (miss_many γ hs hr hr' hD hDS hc hmesh hL (pow_pos hw _)
    (pow_le_one₀ hw.le hw') ?_ hJ).trans
    (exponential_loss hD hw h₂ (zero_lt_one.trans_le hY) hJ' hg (gain_le _))
  rw [← mul_pow]
  exact one_le_pow₀ h₁

end BeyondBox.PowerProbability
