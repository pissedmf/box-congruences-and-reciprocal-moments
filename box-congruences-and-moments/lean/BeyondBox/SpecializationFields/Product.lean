module

public import BeyondBox.SpecializationFields.Uniform
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card

/-!
# Uniform multiplicity for a specified product of ramified primes
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Geometry BeyondBox.BranchFactors
open scoped Classical

namespace BeyondBox.SpecializationFields

/-- Product R in the untruncated multiplicity proposition. -/
def goodProduct (bad : Finset ℕ) (D : ℕ) := supportProduct (ramified bad D)

@[simp] theorem primeFactors_goodProduct (bad : Finset ℕ) (D : ℕ) :
    (goodProduct bad D).primeFactors = ramified bad D := by
  apply Nat.primeFactors_prod
  exact fun _ hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1

variable {τ ι κ : Type*} [Fintype ι] {m B : ℕ} {b : BranchData ι m B}
    {A : Reduced τ} {D : τ → ℕ} {bad : Finset ℕ} {pairs : Datum → Prop}

theorem BoundedFibres.size {f : τ → κ} {U : ℕ} (hu : BoundedFibres f U) (k : κ) :
    {x | f x = k}.Finite ∧ {x | f x = k}.ncard ≤ U := by
  have hs := hu.finite k
  have hc := hu k hs.toFinset fun _ hx => hs.mem_toFinset.mp hx
  exact ⟨hs,by rw [Set.ncard_eq_toFinset_card _ hs]; exact hc⟩

/-- Both finiteness and the uniform numerical bound hold for the full fibre,
including parameters of arbitrarily large height. -/
theorem uniform_product (Q : Contacts A D bad b) (hv : Truncated pairs)
    (models : ∀ s : ℕ, PowerModel pairs A bad s) :
    ∃ U : ℕ, ∀ R : ℕ, {t | goodProduct bad (D t) = R}.Finite ∧
      {t | goodProduct bad (D t) = R}.ncard ≤ U := by
  obtain ⟨U,hu⟩ := uniform_ramification Q hv models
  have h : BoundedFibres (fun t => goodProduct bad (D t)) U := by
    intro R S hS
    apply hu R.primeFactors S
    intro t ht
    rw [← hS t ht, primeFactors_goodProduct]
  exact ⟨U,h.size⟩

end BeyondBox.SpecializationFields
