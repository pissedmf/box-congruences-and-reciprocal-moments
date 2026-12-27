module

public import BeyondBox.DyadicMax.Absolute
public import BeyondBox.MovingDimension.Dimension

/-!
# Uniform supremum rate over the entire B08 testing window
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Filter MeasureTheory MovingDimension Asymptotics

variable {ι : Type*} [DecidableEq ι] {s : ℕ → Finset ι} {ξ : ι → ℝ} {μ c : ℝ}

/-- Supremum form with one starting index for every endpoint convention. -/
theorem ListVariance.ae_sup_bound (h : ListVariance s ξ μ) (hs : Monotone s)
    (h₀ : s 0 = ∅) (hμ : 2 ≤ μ) (hc : 0 < c) (hg : Growth s c) :
    ∀ᵐ y ∂Pairs.Variance.law, ∀ t β : ℝ, 0 < t → 0 < β → β < gain μ t / (3-2/μ) →
      ∀ a b : ℝ, a < b → ∀ᶠ n : ℕ in atTop,
        ∀ J : Set ℝ, Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b →
          0 ≤ supError s ξ t y a b J n ∧
          supError s ξ t y a b J n ≤ intervalCost (2/c) a b * (n:ℝ)^(-β) := by
  filter_upwards [h.ae_intervals hs h₀ hμ hc hg] with y hy
  intro t β ht hβ ha a b hab
  have hp : 0 < cutoff a b := by unfold cutoff; positivity
  filter_upwards [hy t β ht hβ ha a b hab, eventual_mesh ht hp]
    with n hn hcut J hJ hJ'
  have hne : (errors s ξ t y a b J n).Nonempty :=
    Set.Nonempty.image _ (Set.nonempty_Icc.mpr hcut)
  have hb : intervalCost (2/c) a b * (n:ℝ)^(-β) ∈ upperBounds (errors s ξ t y a b J n) := by
    rintro _ ⟨p,hp,rfl⟩
    exact hn p hp.1 hp.2 J hJ hJ'
  refine ⟨?_, csSup_le hne hb⟩
  obtain ⟨x,hx⟩ := hne
  have hx' : 0 ≤ x := by
    obtain ⟨p,_,rfl⟩ := hx
    exact abs_nonneg _
  exact hx'.trans (le_csSup ⟨_,hb⟩ hx)

/-- The almost-sure quantitative conclusion of B08, conditional only on the
nested-list conventions, quadratic size law and the fixed-level arc variances. -/
theorem ListVariance.ae_sup_rate (h : ListVariance s ξ μ) (hs : Monotone s)
    (h₀ : s 0 = ∅) (hμ : 2 ≤ μ) (hc : 0 < c) (hg : Growth s c) :
    ∀ᵐ y ∂Pairs.Variance.law, ∀ t β : ℝ, 0 < t → 0 < β → β < gain μ t / (3-2/μ) →
      ∀ a b : ℝ, a < b → ∀ J : Set ℝ, Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b →
        supError s ξ t y a b J =O[atTop] (fun n : ℕ => (n:ℝ)^(-β)) := by
  filter_upwards [h.ae_sup_bound hs h₀ hμ hc hg] with y hy
  intro t β ht hβ ha a b hab J hJ hJ'
  refine IsBigO.of_bound (intervalCost (2/c) a b) ?_
  filter_upwards [hy t β ht hβ ha a b hab] with n hn
  obtain ⟨hl,hu⟩ := hn J hJ hJ'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-β))]
  exact hu

end BeyondBox.DyadicMax
