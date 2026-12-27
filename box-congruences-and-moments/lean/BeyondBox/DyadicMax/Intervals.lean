module

public import BeyondBox.DyadicMax.Endpoints

/-!
# Rates for arbitrary interval endpoints
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Filter MeasureTheory SelbergArc MovingDimension

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ} {μ K y t β a b c : ℝ}

def intervalCost (K a b : ℝ) : ℝ := endpointCost K a + endpointCost K b + 2

/-- Bracket all endpoint conventions at once. The resulting starting index is
independent of the testing scale and of the set between the open and closed intervals. -/
theorem SideRates.intervals (h : SideRates s ξ μ K y) (hμ : 2 ≤ μ) (hK : 0 < K)
    (ht : 0 < t) (hβ : 0 < β) (ha : admissible μ t β) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n:ℝ)^(-t) ≤ p → p ≤ cutoff a b →
      ∀ J : Set ℝ, Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b →
        |intervalCount (s n) ξ y p J / ((s n).card*p) - (b-a)| ≤
          intervalCost K a b * (n:ℝ)^(-β) := by
  filter_upwards [h.shifted hμ hK ht hβ ha a, h.shifted hμ hK ht hβ ha b,
    eventual_mesh hβ zero_lt_one, eventual_mesh hβ (half_pos (sub_pos.mpr hab)),
    eventually_gt_atTop 0] with n hl hu h₁ h₂ hn p hnp hcut J hJ hJ'
  have hp : 0 < p := (by positivity : 0 < (n:ℝ)^(-t)).trans_le hnp
  let d := (n:ℝ)^(-β)
  have hd : 0 < d := by unfold d; positivity
  have hd' : |d| = (n:ℝ)^(-β) := abs_of_pos hd
  have hd'' : |-d| = (n:ℝ)^(-β) := (abs_neg d).trans hd'
  have haPlus := cutoff_room hp hcut (le_max_left |a| |b|) (hd'.le.trans h₁)
  have hbPlus := cutoff_room hp hcut (le_max_right |a| |b|) (hd'.le.trans h₁)
  have haMinus := cutoff_room hp hcut (le_max_left |a| |b|) (hd''.le.trans h₁)
  have hbMinus := cutoff_room hp hcut (le_max_right |a| |b|) (hd''.le.trans h₁)
  have h₃ := abs_le.mp (hl d hd' p hp hnp haPlus)
  have h₄ := abs_le.mp (hu d hd' p hp hnp hbPlus)
  have h₅ := abs_le.mp (hl (-d) hd'' p hp hnp haMinus)
  have h₆ := abs_le.mp (hu (-d) hd'' p hp hnp hbMinus)
  simp only [← sub_eq_add_neg] at haMinus hbMinus h₅ h₆
  have hd₂ : d ≤ (b-a)/2 := h₂
  have hi : a+d ≤ b-d := by linarith
  have ho : a-d ≤ b+d := by linarith
  have hs := inside_outside hJ hJ' hd hp (s n) ξ y
  have hden : 0 ≤ ((s n).card:ℝ)*p := by positivity
  have hin := div_le_div_of_nonneg_right hs.1 hden
  have hout := div_le_div_of_nonneg_right hs.2 hden
  rw [sub_mul (b-d) (a+d) p, count_signed haPlus hbMinus (mul_le_mul_of_nonneg_right hi hp.le),
    sub_div] at hin
  rw [sub_mul (b+d) (a-d) p, count_signed haMinus hbPlus (mul_le_mul_of_nonneg_right ho hp.le),
    sub_div] at hout
  rw [abs_le, intervalCost]
  constructor
  · linarith only [h₃.2, h₆.1, hin, show d = (n:ℝ)^(-β) from rfl]
  · linarith only [h₅.1, h₄.2, hout, show d = (n:ℝ)^(-β) from rfl]

theorem mass_from_growth (hc : 0 < c) (hg : Growth s c) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 ≤ (2 / c) * ((s n).card:ℝ) := by
  filter_upwards [hg.eventually_bounds hc (by norm_num : (0:ℝ) < 1/2)] with n hn
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [hn.1]

variable [DecidableEq ι]

/-- Uniform quantitative interval conclusion from fixed-level integrated estimates.
Both continuous endpoints and the admissible exponents are chosen after the center. -/
theorem ListVariance.ae_intervals (h : ListVariance s ξ μ) (hs : Monotone s)
    (h₀ : s 0 = ∅) (hμ : 2 ≤ μ) (hc : 0 < c) (hg : Growth s c) :
    ∀ᵐ y ∂Pairs.Variance.law, ∀ t β : ℝ, 0 < t → 0 < β → β < gain μ t / (3-2/μ) →
      ∀ a b : ℝ, a < b → ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n:ℝ)^(-t) ≤ p → p ≤ cutoff a b →
        ∀ J : Set ℝ, Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b →
          |intervalCount (s n) ξ y p J / ((s n).card*p) - (b-a)| ≤
            intervalCost (2/c) a b * (n:ℝ)^(-β) := by
  have hK : 0 < 2/c := by positivity
  filter_upwards [h.ae_sides hs h₀ hμ hK (mass_from_growth hc hg)] with y hy
  intro t β ht hβ ha a b hab
  exact hy.intervals hμ hK ht hβ ((admissible_iff hμ).mpr ha) hab

end BeyondBox.DyadicMax
