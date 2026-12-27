module

public import BeyondBox.SymmetricCover.Symmetry
public import BeyondBox.SpecializationFields.Sextic

/-!
# The two base lifts and the count of exceptional parameter sets
-/

@[expose] public section

noncomputable section

open Set BeyondBox.SpecializationFields
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {Γ τ : Type*} [Group Γ] [MulAction Γ τ]

/-- The involution on the two coordinates of the affine model. -/
theorem negative_lift {K : Type*} [Field K] (x y : K) :
    ((-y) ^ 2 = (x ^ 2 + x + 1) ^ 3 + x ^ 2 * (x + 1) ^ 2 ↔
      y ^ 2 = (x ^ 2 + x + 1) ^ 3 + x ^ 2 * (x + 1) ^ 2) ∧
    (-y) / (x * (x + 1)) = -(y / (x * (x + 1))) := by
  rw [neg_sq, neg_div]
  exact ⟨Iff.rfl, rfl⟩

/-- The geometric input is that lifting automorphisms preserve the two
branch pairs, and that identity and the hyperelliptic involution descend.
The parameters may be restricted to the connected rational fibres. -/
structure LiftAction (Γ τ : Type*) [Group Γ] [MulAction Γ τ] (neg : τ → τ) where
  coord : τ → ℚ
  coord_inj : Function.Injective coord
  coord_neg : ∀ t, coord (neg t) = -coord t
  base : Γ → ℚ → ℚ
  faithful : Function.Injective base
  pairs : ∀ γ, base γ ∈ pairStabilizer
  involution : ∃ γ, base γ = fun t => -t
  identity : base 1 = id
  compatibility : ∀ γ t, coord (γ • t) = base γ (coord t)

variable {neg : τ → τ} (A : LiftAction Γ τ neg)
include A

theorem LiftAction.size [Fintype Γ] : Fintype.card Γ = 2 := by
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_range_of_injective A.faithful]
  exact stabilizer_card _ (by rintro _ ⟨g, rfl⟩; exact A.pairs g) ⟨1, A.identity⟩ A.involution

theorem LiftAction.orbit (x y : τ) : sameOrbit Γ x y ↔ y = x ∨ y = neg x := by
  constructor
  · rintro ⟨g, rfl⟩
    have h := A.pairs g
    rw [pairStabilizer_eq] at h
    rcases h with h | h
    · change A.base g = id at h
      left
      apply A.coord_inj
      rw [A.compatibility, h, id_eq]
    · change A.base g = fun t => -t at h
      right
      apply A.coord_inj
      rw [A.compatibility, h, A.coord_neg]
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    obtain ⟨g, hg⟩ := A.involution
    refine ⟨g, A.coord_inj ?_⟩
    rw [A.compatibility, hg, A.coord_neg]

theorem LiftAction.symmetry {κ : Type*} {f : τ → κ} (hf : ∀ x, f (neg x) = f x) :
    Symmetry Γ f where
  invariant g x := by
    rcases (A.orbit x (g • x)).mp ⟨g, rfl⟩ with h | h
    · rw [h]
    · rw [h, hf]
  fixed g hg S hs := by
    have he : A.base g = fun t => -t := by
      have h := A.pairs g
      rw [pairStabilizer_eq] at h
      rcases h with h | h
      · exact (hg (A.faithful (Eq.trans h A.identity.symm))).elim
      exact h
    have hz (x : τ) (hx : x ∈ S) : A.coord x = 0 := by
      have e := A.compatibility g x
      rw [hs x hx, he] at e
      linarith
    exact le_trans (Finset.card_le_one.mpr (fun x hx y hy =>
      A.coord_inj ((hz x hx).trans (hz y hy).symm))) (by decide)

end BeyondBox.SymmetricCover
