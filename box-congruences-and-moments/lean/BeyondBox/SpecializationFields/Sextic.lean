module

public import BeyondBox.SpecializationFields.Asymptotic
public import BeyondBox.SymmetricCover.PowerSaving

/-!
# Two parameters in the sextic symmetric-group specialization
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.SymmetricCover
open scoped Classical

namespace BeyondBox.SpecializationFields

variable {Γ τ κ : Type*} [Group Γ] [Fintype Γ] [MulAction Γ τ] {f : τ → κ} {k : κ}

/-- The assertion concerns the entire fibre, including any parameters
outside the retained height or prime-power ranges. -/
def twoParameters (neg : τ → τ) (f : τ → κ) (k : κ) : Prop :=
  ∃ x, x ≠ neg x ∧ ∀ y, f y = k ↔ y = x ∨ y = neg x

theorem regularFibre.paired (h : regularFibre Γ f k)
    (hk : Fintype.card Γ = 2) (neg : τ → τ)
    (he : ∀ x y, sameOrbit Γ x y ↔ y = x ∨ y = neg x) :
    twoParameters neg f k := by
  obtain ⟨x,_,hf,hx⟩ := h
  refine ⟨x,?_,fun y => (hx y).trans (he x y)⟩
  intro ht
  have hp (g : Γ) : g • x = x := by
    rcases (he x (g • x)).mp ⟨g,rfl⟩ with h|h
    · exact h
    exact h.trans ht.symm
  obtain ⟨g,h,_,_,hne⟩ := one_lt_card_iff.mp
    (show 1 < (univ : Finset Γ).card by rw [card_univ,hk]; decide)
  exact hne (hf ((hp g).trans (hp h).symm))

def extraFields (S : Finset τ) (neg : τ → τ) (f : τ → κ) :=
  (S.image f).filter fun k => ¬twoParameters neg f k

theorem sextic_field_asymptotic {S : ℝ → Finset τ} {V I : ℝ}
    (h : Conclusions Γ S f V I (2 / (14 : ℝ)) ((2 - (1 - 2 * 6 / 14) / 2000) / (14 : ℝ)))
    (hk : Fintype.card Γ = 2) (neg : τ → τ)
    (he : ∀ x y, sameOrbit Γ x y ↔ y = x ∨ y = neg x) :
    Estimate (fun X => ((S X).image f).card) (coefficient V I) (1 / 7) (1 / 196000) ∧
      Upper (fun X => (extraFields (S X) neg f).card) (1 / 7 - 1 / 196000) := by
  have hm := h.fields
  rw [hk] at hm
  apply specialize _ _ V I hm
  apply h.exceptions.mono
  apply Eventually.of_forall
  intro X
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hz,hn⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,fun hr => hn (regularFibre.paired hr hk neg he)⟩

end BeyondBox.SpecializationFields
