module

public import BeyondBox.DyadicMax.Sides
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Endpoint perturbations with no multiplicity hypothesis
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Filter Pairs.Spectrum SelbergArc MovingDimension

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ} {μ K y t β p : ℝ}

/-- A tiny displacement of an endpoint at zero can be controlled at a smaller
spatial scale, because the strict exponent condition has room for that scale. -/
theorem smaller_scale (hμ : 2 ≤ μ) (hβ : 0 < β) (ha : admissible μ t β) :
    ∃ γ : ℝ, 0 < γ ∧ admissible μ (t+β) γ := by
  unfold admissible at *
  have hr : 0 < 4 - (2*μ-2)*(t+β) := by
    have : 0 < μ * β := mul_pos (by linarith) hβ
    linarith
  have hd : 0 < 3*μ-2 := by linarith
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (div_pos hr hd)
  replace hγ' := (lt_div_iff₀ hd).mp hγ'
  exact ⟨γ,hγ,by linarith⟩

theorem primitive_error (s : ℕ → Finset ι) (ξ : ι → ℝ) (y x : ℝ) (n : ℕ)
    (hp : 0 < p) :
    |primitive (s n) ξ y (x*p) / ((s n).card*p) - x| =
      |side s ξ y (decide (x < 0)) n (|x| * p) / ((s n).card*(|x| * p)) - 1| * |x| := by
  rw [← abs_mul]
  congr 1
  by_cases hx : x = 0
  · subst x
    simp [primitive, count]
  by_cases hM : (s n).card = 0
  · simp [hM]
  have hM' : 0 < ((s n).card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM
  rcases lt_or_gt_of_ne hx with h | h
  · simp only [primitive, ite_eq_right (mul_neg_of_neg_of_pos h hp).not_ge,
      side, left, decide_eq_true h, ↓reduceIte, abs_of_neg h, neg_mul, neg_neg]
    field_simp
  · simp only [primitive, ite_eq_left (mul_pos h hp).le, side, left, decide_eq_false h.not_gt,
      Bool.false_eq_true, ↓reduceIte, abs_of_pos h]
    field_simp

def endpointCost (K a : ℝ) : ℝ := 4 * (K+1) * (|a|+1)

theorem eventual_mesh {x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) ≤ x :=
  ((tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds hx)

/-- Perturb a fixed endpoint by either sign of `n^(-β)`. Away from zero, use the
original rate on a comparable arc. At zero, use the shorter-scale rate only as
an upper bound and retain the factor from the length of the perturbed arc. -/
theorem SideRates.shifted (h : SideRates s ξ μ K y) (hμ : 2 ≤ μ) (hK : 0 < K)
    (ht : 0 < t) (hβ : 0 < β) (ha : admissible μ t β) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d| = (n:ℝ)^(-β) → ∀ p : ℝ, 0 < p →
      (n:ℝ)^(-t) ≤ p → |(a+d)*p| ≤ 1/4 →
      |primitive (s n) ξ y ((a+d)*p) / ((s n).card*p) - (a+d)| ≤
        endpointCost K a * (n:ℝ)^(-β) := by
  by_cases hx : a = 0
  · subst a
    obtain ⟨γ,hγ,hγ'⟩ := smaller_scale hμ hβ ha
    filter_upwards [h _ _ 1 (add_pos ht hβ) hγ hγ' zero_lt_one,
      eventual_mesh hγ zero_lt_one, eventually_gt_atTop 0] with n hn hγn hpos d hd p hp hnp hh
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hpos
    rw [zero_add, abs_mul, abs_of_pos hp, hd] at hh
    have hlo : 1 * (n:ℝ)^(-(t+β)) ≤ (n:ℝ)^(-β) * p := by
      rw [one_mul, show -(t+β) = -β + -t by ring, Real.rpow_add hnr]
      exact mul_le_mul_of_nonneg_left hnp (by positivity)
    rw [zero_add, primitive_error s ξ y _ _ hp, hd]
    apply (mul_le_mul_of_nonneg_right (hn (decide (d < 0)) _ hlo (by linarith)) (by positivity)).trans
    simp only [endpointCost, abs_zero, zero_add, mul_one]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hγn) (by positivity)
  have hx' := abs_pos.mpr hx
  filter_upwards [h _ _ _ ht hβ ha (half_pos hx'), eventual_mesh hβ (half_pos hx'),
    eventual_mesh hβ zero_lt_one] with n hn hsmall hone d hd p hp hnp hh
  have ha' : |a| ≤ |a+d|+|d| := by
    simpa only [add_neg_cancel_right, abs_neg] using abs_add_le (a+d) (-d)
  have hlow : |a|/2 * (n:ℝ)^(-t) ≤ |a+d| * p :=
    mul_le_mul (by linarith) hnp (by positivity) (abs_nonneg _)
  have hhigh : |a+d| ≤ |a|+1 :=
    (abs_add_le a d).trans (add_le_add_right (hd.le.trans hone) _)
  rw [abs_mul, abs_of_pos hp] at hh
  rw [primitive_error s ξ y _ _ hp]
  calc
    _ ≤ (4 * (K+1) * (n:ℝ)^(-β)) * (|a|+1) :=
      mul_le_mul (hn (decide (a+d < 0)) _ hlow (by linarith)) hhigh (abs_nonneg _) (by positivity)
    _ = _ := by unfold endpointCost; ring

end BeyondBox.DyadicMax
