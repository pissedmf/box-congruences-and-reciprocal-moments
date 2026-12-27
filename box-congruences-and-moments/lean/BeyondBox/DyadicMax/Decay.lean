module

public import BeyondBox.DyadicMax.Tail
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Dyadic summability of the joint failure probabilities
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Pairs.Variance Filter MeasureTheory

variable {r q t β ε c E K : ℝ}

/-- A negative dyadic power absorbs every fixed power of the number of levels. -/
theorem summable_dyadic {w : ℝ} (hw : w < 0) (d : ℕ) :
    Summable (fun m : ℕ => (m:ℝ)^d * ((2:ℝ)^m)^w) := by
  have hr : ‖(2:ℝ)^w‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hw
  apply (summable_pow_mul_geometric_of_norm_lt_one d hr).congr
  intro m
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (m:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

/-- The two B08 powers, including a fixed loss `ε` and a polynomial in the dyadic index. -/
theorem summable_tail (h₁ : ε + (2*β-2+t) < 0)
    (h₂ : ε + (β*(3-q)-r+t*(2-q)) < 0) (d : ℕ) (K c E : ℝ) :
    Summable (fun m : ℕ => K * (m:ℝ)^d * ((2:ℝ)^m)^ε * tail r q t β c E ((2:ℝ)^m)) := by
  have h := ((summable_dyadic h₁ d).mul_left (K * c^(-1:ℝ))).add
    ((summable_dyadic h₂ d).mul_left (K * c^(q-2) * E^(1-q)))
  apply h.congr
  intro m
  simp only [tail]
  rw [Real.rpow_add (by positivity : 0 < (2:ℝ)^m) ε (2*β-2+t),
    Real.rpow_add (by positivity : 0 < (2:ℝ)^m) ε (β*(3-q)-r+t*(2-q))]
  ring

/-- Almost-sure exclusion for any exceptional sets with the two-power upper bound
and an arbitrary polylogarithmic factor, even if it applies only at large scales. -/
theorem ae_of_tail {A : ℕ → Set ℝ} {d : ℕ} (h₁ : ε + (2*β-2+t) < 0)
    (h₂ : ε + (β*(3-q)-r+t*(2-q)) < 0)
    (hA : ∀ᶠ m in atTop, law.real (A m) ≤
      K * (m:ℝ)^d * ((2:ℝ)^m)^ε * tail r q t β c E ((2:ℝ)^m)) :
    ∀ᵐ y ∂law, ∀ᶠ m in atTop, y ∉ A m :=
  ae_eventually_avoid (summable_tail h₁ h₂ d K c E) hA

/-- Choose a common positive loss allowance when both limiting powers are negative. -/
theorem exists_loss (h₁ : 2*β-2+t < 0) (h₂ : β*(3-q)-r+t*(2-q) < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε + (2*β-2+t) < 0 ∧ ε + (β*(3-q)-r+t*(2-q)) < 0 := by
  obtain ⟨ε, he, he'⟩ := exists_between
    (lt_min (neg_pos.mpr h₁) (neg_pos.mpr h₂))
  obtain ⟨ha,hb⟩ := lt_min_iff.mp he'
  exact ⟨ε, he, by linarith, by linarith⟩

end BeyondBox.DyadicMax
