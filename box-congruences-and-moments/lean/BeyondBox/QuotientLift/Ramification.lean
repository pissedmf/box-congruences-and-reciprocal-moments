module

public import BeyondBox.QuotientLift.Galois

/-!
# Local arithmetic for the absolute discriminant
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open Finset IntermediateField

variable {G J : Type*} [Group G] [Group J]

/-- Local arithmetic, independent of the choice of the quintics. Outside a
fixed set the quotient is unramified, and one uses cyclic tame inertia and
the tame different formula. At exceptional primes only finiteness of the
possible discriminant exponents for the fixed group is used. -/
structure Ramification (G : Type*) [Group G] (q : ΓQ →* J) where
  inertia : ℕ → Subgroup ΓQ
  bad : Finset ℕ
  prime : ∀ p ∈ bad, Nat.Prime p
  unramified : ∀ p : ℕ, p.Prime → p ∉ bad → inertia p ≤ q.ker
  finite : ∀ p ∈ bad, {a : ℕ | ∃ E : Inside, FiniteDimensional ℚ E ∧ HasGroup G E ∧
    (absDisc E).factorization p = a}.Finite
  cyclic : ∀ f : ΓQ →* G, Surjective f → OpenKernel f →
    ∀ p : ℕ, p.Prime → p ∉ bad → IsCyclic ((inertia p).map f)
  tame : ∀ f : ΓQ →* G, Surjective f → OpenKernel f → ∀ p : ℕ, p.Prime → p ∉ bad →
    (absDisc (fixedField f.ker)).factorization p * Nat.card ((inertia p).map f) =
      Nat.card G * (Nat.card ((inertia p).map f) - 1)

namespace Ramification

variable {q : ΓQ →* J} (R : Ramification G q)

def exceptionalOrders (p : ℕ) :=
  if h : p ∈ R.bad then (R.finite p h).toFinset else ∅

def arithmetic (proj : G →* J) : Arithmetic proj q where
  disc H := absDisc (fixedField H)
  inertia := R.inertia
  bad := R.bad
  prime := R.prime
  exponent p := (R.exceptionalOrders p).sup id
  ker := R.unramified
  pos _ hf := absDisc_pos _ hf.field.1
  cyclic f hf := R.cyclic f hf.onto hf.cont
  tame f hf := R.tame f hf.onto hf.cont
  wild := by
    intro f hf p hp
    have hm : (absDisc (fixedField f.ker)).factorization p ∈ R.exceptionalOrders p := by
      rw [exceptionalOrders, dite_eq_left hp, Set.Finite.mem_toFinset]
      exact ⟨_, hf.field.1,hf.field.2.group,rfl⟩
    exact Finset.le_sup (f := id) hm

end Ramification
end BeyondBox.QuotientLift
