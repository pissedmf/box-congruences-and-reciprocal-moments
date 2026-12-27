module

public import BeyondBox.QuotientLift.IdealData
public import BeyondBox.QuotientLift.Moves

/-!
# Passing local root-fixing conditions to an individual ideal
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open Polynomial NumberField

variable {G J I U : Type*} [Group G] [Group J] {q : ΓQ →* J}
variable {D : Coordinates G J I} {C : D.Chart q U} {L : Arithmetic D.π q}
variable {K : U → Type} [∀ u, Field (K u)] [∀ u, NumberField (K u)]

namespace Places

variable (T : Places C L K)

/-- Local tests stated entirely in terms of the roots of a polynomial.
No permutation representation, global group or sign is prescribed here. -/
structure RootTests (u : U) (a : Ideal (𝓞 (K u))) (p : Qbar[X]) : Prop where
  fixed : ∀ v ∈ T.bad u, multiplicity v.asIdeal a = T.ord u v
  clean : ∀ v, v ∉ T.bad u → ¬ v.asIdeal ^ 2 ∣ a
  ram : ∀ v, v ∉ T.bad u → (v.asIdeal ∣ a ↔ ∃ s ∈ T.inertia u v, Moves p s.val)
  two : ∀ v, v ∉ T.bad u → ∀ s ∈ T.inertia u v, ¬ Moves p (s.val ^ 2)
  test : ∀ j, ∀ n : ℕ, n = 3 ∨ n = 5 → ∀ i, C.index i = u →
    let s := (T.frob j n i).val
    (i = C.base j → Moves p s ∧ ¬ Moves p (s ^ n)) ∧
    (i ≠ C.base j → ¬ Moves p s)

variable {T} {u : U} {a : Ideal (𝓞 (K u))} {p : Qbar[X]}

private lemma val_cast {i j : U} (h : i = j) (s : C.stabilizer i) :
    ((h ▸ s) : C.stabilizer j).val = s.val := by cases h; rfl

theorem RootTests.admissible (ht : T.RootTests u a p) (ha : a ≠ 0)
    (R : RootSystem p) (ρ : C.stabilizer u →* FivePerm)
    (hc : OpenKernel ρ) (act : ∀ (s : C.stabilizer u) i, s.val (R.r i) = R.r (ρ s i))
    (hs : ∀ s, Perm.sign (ρ s) = D.χ (q s.val) (C.base u)) : T.admissible u a := by
  refine ⟨⟨ha,ht.fixed,ht.clean,ρ,hs,hc,?_,?_,?_⟩⟩
  · intro v hv
    rw [ht.ram v hv]
    exact exists_congr fun s ↦ and_congr_right fun _ ↦ RootSystem.moves_iff act s
  · intro v hv s h
    exact (RootSystem.trivial_power act s 2).mpr (ht.two v hv s h)
  · intro j n hn i hi
    have h := ht.test j n hn i hi
    let s : C.stabilizer u := hi ▸ T.frob j n i
    have he : s.val = (T.frob j n i).val := val_cast hi _
    change orderOf (ρ s) = _
    split
    · next e =>
      have hp : n.Prime := by rcases hn with rfl | rfl <;> decide
      apply RootSystem.prime_order act hp
      · rw [he]
        exact (h.1 e).1
      · rw [he]
        exact (h.1 e).2
    · next e =>
      rw [orderOf_eq_one_iff,RootSystem.trivial_iff act,he]
      exact h.2 e

end Places
end BeyondBox.QuotientLift
