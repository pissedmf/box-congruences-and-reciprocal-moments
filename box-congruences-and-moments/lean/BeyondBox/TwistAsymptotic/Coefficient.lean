module

public import BeyondBox.TwistAsymptotic.Count
public import BeyondBox.TwistAsymptotic.Crossing
public import BeyondBox.TwistAsymptotic.Upper
public import BeyondBox.TwistAsymptotic.Pairs

/-!
# Transition and all-cutoff estimates for the canonical count
-/

@[expose] public section

noncomputable section

open Filter Topology Asymptotics BeyondBox.RadicalBound
open scoped Classical

namespace BeyondBox.TwistAsymptotic

variable {A B : ℤ} {α α₁ α₂ c₁ c₂ : ℝ}

theorem canonical_upper (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (ha : 0 < α)
    (hd : Density (parameterHeight (A := A) (B := B)) parameterValue 4 2)
    {ε : ℝ} (hε : 0 < ε) :
    countN A B α =O[atTop] fun X => X ^ (1 / 2 + ε) :=
  all_cutoffs_upper (height_data h) ha hd hε

/-- Isolates the effect of a genuinely new positive fraction of the
main scale. Existence of either limiting coefficient is separate. -/
theorem separated_limits {f g : ℝ → ℝ} {ℓ : ℕ}
    (hf : Tendsto (fun X => f X / mainScale ℓ X) atTop (𝓝 c₁))
    (hg : Tendsto (fun X => g X / mainScale ℓ X) atTop (𝓝 c₂))
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop, c * mainScale ℓ X ≤ g X - f X) :
    c₁ < c₂ := by
  obtain ⟨c, hc, he⟩ := h
  have hle : c ≤ c₂ - c₁ := by
    apply ge_of_tendsto (hg.sub hf)
    filter_upwards [he, eventually_mainScale_pos ℓ] with X hx hp
    rw [← sub_div, le_div_iff₀ hp]
    exact hx
  linarith

/-- A family of independent pairs, its cardinality estimate, and the
specialization of the one-dimensional free part for the other rows. -/
def PairInput (A B : ℤ) (α : ℝ) : Prop :=
  ∃ (V : Type) (P : ℝ → Finset V) (U : ℝ → Finset ((ℕ × ℚ) × ℚ)),
    PairCases A B (canonicalHeight A B) (canonicalC A B) (1 / 8 + α) (branchCount A B) U ∧
    (TwistRank.count P =O[atTop] fun X => X ^ (1 / 3 : ℝ)) ∧
    ∀ᶠ X in atTop, (U X).card ≤ (P X).card

theorem PairInput.rows (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (ha : 0 < α)
    (p : PairInput A B α) :
    MultiplicityData positiveTwists (rows A B) (branchCount A B) (1 / 8 + α) := by
  obtain ⟨_, P, _, hc, hp, hu⟩ := p
  exact multiplicity_of_projection P (height_data h) (by linarith) hc hp hu

theorem canonical_gain (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (ha : 1 / 8 ≤ α₁) (hab : α₁ < α₂) (hb : α₂ ≤ 0.1252)
    (hc : CrossingData A B α₁ α₂ (factorCount A B - 1))
    (hp : PairInput A B α₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop,
      c * mainScale (factorCount A B + 1) X ≤ countN A B α₂ X - countN A B α₁ X := by
  obtain ⟨c, hpos, he⟩ := crossing_twists (height_data h)
    (fun d _ _ x _ _ => height_upper h d x) (branches_exact A B) ha hab hb hc
    (PairInput.rows h (by linarith) hp)
  have hn : 0 < factorCount A B := factors_pos A B
  rw [show factorCount A B - 1 + 2 = factorCount A B + 1 by omega] at he
  refine ⟨c, hpos, ?_⟩
  filter_upwards [he] with X hx
  rw [newTwists_eq (fun _ hd => pointRows_mono (height_data h) hd hab.le)] at hx
  exact hx

theorem increasing_coefficients (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (ha : 1 / 8 ≤ α₁) (hab : α₁ < α₂) (hb : α₂ ≤ 0.1252)
    (hc : CrossingData A B α₁ α₂ (factorCount A B - 1)) (hp : PairInput A B α₂)
    (h₁ : Tendsto (fun X => countN A B α₁ X / mainScale (factorCount A B + 1) X)
      atTop (𝓝 c₁))
    (h₂ : Tendsto (fun X => countN A B α₂ X / mainScale (factorCount A B + 1) X)
      atTop (𝓝 c₂)) : c₁ < c₂ :=
  separated_limits h₁ h₂ (canonical_gain h ha hab hb hc hp)

end BeyondBox.TwistAsymptotic
