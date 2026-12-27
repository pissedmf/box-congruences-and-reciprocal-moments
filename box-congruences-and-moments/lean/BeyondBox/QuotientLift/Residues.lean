module

public import BeyondBox.QuotientLift.Residue
public import BeyondBox.QuotientLift.Local

/-!
# Local classification for each stabilizer field from ordinary and odd contacts
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open NumberField WeightedDiagonal Polynomial

variable {G J I U : Type*} [Group G] [Group J] {q : ΓQ →* J}
variable {D : Coordinates G J I} {C : D.Chart q U} {L : Arithmetic D.π q}
variable {K : U → Type} [∀ u, Field (K u)] [∀ u, NumberField (K u)]
variable {k : ℕ} {B : ℝ → Finset (Point k)} {N : Point k → ℕ}

namespace Places

variable (T : Places C L K)

/-- Residue data before applying the squarefree sieve. For ordinary
contacts all reductions are distinct. At the designated simple contacts,
fibres have size at most two, with a half-integral root difference. -/
structure Residues (u : U) (a : Ideal (𝓞 (K u))) (p : Qbar[X])
    (S : SieveData B N) (x : Point k) : Prop where
  fixed : ∀ v ∈ T.bad u, multiplicity v.asIdeal a = T.ord u v
  place : ∀ v, v ∉ T.bad u → ∃ i : S.I,
    let H := (T.inertia u v).map (C.stabilizer u).subtype
    S.ord i x = multiplicity v.asIdeal a ∧
    (S.ord i x = 0 → ∃ M : Reduction p H, M.ordinary) ∧
    (S.ord i x = 1 → i ∉ S.support (S.base x) →
      (∃ M : Reduction p H, M.paired) ∧ Nonempty (OddContact p H))
  test : ∀ j, ∀ n : ℕ, n = 3 ∨ n = 5 → ∀ i, C.index i = u →
    ∃ M : TestPrime p (T.frob j n i).val,
      (i = C.base j → ¬ M.split 1 ∧ M.split n) ∧
      (i ≠ C.base j → M.split 1)

variable {T} {u : U} {a : Ideal (𝓞 (K u))} {p : Qbar[X]} {S : SieveData B N}
variable {x : Point k}

theorem Residues.localData (h : T.Residues u a p S x)
    (hs : ∀ s ∈ C.stabilizer u, Stable p s) : T.LocalData u a p S x where
  fixed := h.fixed
  place := by
    intro v hv
    obtain ⟨i,hi,h₀,h₁⟩ := h.place v hv
    refine ⟨i,hi,fun he s ht ↦ ?_,fun he hm ↦ ?_⟩
    · obtain ⟨M,hM⟩ := h₀ he
      exact M.ordinary_fixed (hs _ s.property) ⟨s,ht,rfl⟩ hM
    · obtain ⟨⟨M,hM⟩,⟨A⟩⟩ := h₁ he hm
      obtain ⟨g,⟨s,ht,rfl⟩,hg⟩ := A.moved
      exact ⟨⟨s,ht,hg⟩,fun g hg ↦ M.paired_square (hs _ g.property) ⟨g,hg,rfl⟩ hM⟩
  test := by
    intro j n hn i hi
    obtain ⟨M,h₁,h₂⟩ := h.test j n hn i hi
    have ht : Stable p (T.frob j n i).val :=
      hs _ (by rw [← hi]; exact (T.frob j n i).property)
    refine ⟨fun he ↦ ⟨?_,(M.split_iff ht n).mp (h₁ he).2⟩,
      fun he ↦ (M.split_one ht).mp (h₂ he)⟩
    by_contra hm
    exact (h₁ he).1 ((M.split_one ht).mpr hm)

end Places
end BeyondBox.QuotientLift
