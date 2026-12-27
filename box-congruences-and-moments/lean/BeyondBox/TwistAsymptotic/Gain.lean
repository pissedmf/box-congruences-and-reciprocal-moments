module

public import BeyondBox.TwistAsymptotic.Conditional

/-!
# New directions and newly qualifying twists
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- Count rows that become nonempty at the larger threshold. -/
def newTwists (D : Finset ℕ) (S T : ℕ → Finset ℚ) : ℝ :=
  ((D.filter fun d => (T d).Nonempty ∧ ¬(S d).Nonempty).card : ℝ)

theorem newTwists_eq {D : Finset ℕ} {S T : ℕ → Finset ℚ}
    (h : ∀ d ∈ D, S d ⊆ T d) : newTwists D S T = twists D T - twists D S := by
  rw [newTwists, ← sum_boole, twists, twists, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  by_cases hs : (S d).Nonempty
  · simp [hs, hs.mono (h d hd)]
  · simp [hs]

/-- Newly eligible directions, tagged with their twist. -/
def newDirections (D : Finset ℕ) (S T : ℕ → Finset ℚ) : Finset (Σ _d : ℕ, ℚ) :=
  D.sigma fun d => T d \ S d

theorem newDirections_card {D : Finset ℕ} {S T : ℕ → Finset ℚ}
    (h : ∀ d ∈ D, S d ⊆ T d) :
    ((newDirections D S T).card : ℝ) = directions D T - directions D S := by
  rw [newDirections, card_sigma, Nat.cast_sum, directions, directions, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  rw [card_sdiff_of_subset (h d hd), Nat.cast_sub (card_le_card (h d hd))]

/-- Conditional upgrade from a directional gain to a gain of twists.
The multiplier cutoff is still exactly one throughout this interval. -/
theorem gain_transfer {D : ℝ → Finset ℕ} {S : ℝ → ℝ → ℕ → Finset ℚ}
    {A B : ℚ} {R : Finset ℚ} {ℓ : ℕ} {α₁ α₂ c : ℝ}
    (h₁ : 1 / 8 ≤ α₁) (h₁₂ : α₁ < α₂) (h₂ : α₂ ≤ 0.1252)
    (hR : RootSet A B R)
    (h : ∀ᶠ X in atTop, ∀ d ∈ D X, Eligible A B R (S α₁ X d))
    (hsub : ∀ᶠ X in atTop, ∀ d ∈ D X, S α₁ X d ⊆ S α₂ X d)
    (hm : MultiplicityData D S (R.card + 1) (1 / 8 + α₂))
    (hc : 0 < c) (hg : ∀ᶠ X in atTop,
      c * mainScale ℓ X ≤ directions (D X) (S α₂ X) - directions (D X) (S α₁ X)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ X in atTop,
      c' * mainScale ℓ X ≤ newTwists (D X) (S α₁ X) (S α₂ X) := by
  obtain ⟨C, he⟩ := first_error (by linarith) (by linarith) hm
  let w := ((R.card + 1 : ℕ) : ℝ)
  have hw : 0 < w := by unfold w; positivity
  have ht := power_log_negligible (show (1 / 3 : ℝ) < 1 / 2 by norm_num) C 0 ℓ
  refine ⟨(c / 2) / w, by positivity, ?_⟩
  filter_upwards [h, hsub, hg, he, eventually_mainScale_pos ℓ,
    (tendsto_order.mp ht).2 _ (half_pos hc)] with X hh hs hd ha hp hx
  rw [pow_zero, mul_one, div_lt_iff₀ hp] at hx
  rw [newTwists_eq hs, div_mul_eq_mul_div, div_le_iff₀ hw]
  unfold w
  linarith [(abs_le.mp ha).2, count_lower hR hh]

end BeyondBox.TwistAsymptotic
