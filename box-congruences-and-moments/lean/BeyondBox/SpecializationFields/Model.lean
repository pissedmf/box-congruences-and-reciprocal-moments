module

public import BeyondBox.SpecializationFields.Charge
public import BeyondBox.BranchFactors.Cover

/-!
# Recovering the contact record from the discriminant and inertia data
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.BranchFactors
open scoped Classical

namespace BeyondBox.SpecializationFields

variable {ι τ : Type*} [Fintype ι] {m B : ℕ} {A : Reduced τ} {bad : Finset ℕ}

/-- The good-prime set may be shrunk to work for two covers at once. -/
def contactsOfCover (G : Cover A ι m B) (hb : G.bad.primeFactors ⊆ bad) :
    Contacts A G.disc bad G.branch where
  degree := G.degree
  pos := G.positive
  disc := fun t => (G.dpos t).ne'
  tame := by
    intro t p hp h
    rw [G.factors]
    exact (G.branch.good_val (G.pos t)
      (G.tame t p hp fun hd => h (hb (hp.mem_primeFactors hd G.bpos.ne')))).1
  value := fun i t => G.f t i
  H := fun i => log (G.c i)
  growth := by
    intro i t
    refine (log_le_log (Nat.cast_pos.mpr (G.pos t i)) (G.bounded t i)).trans ?_
    rw [log_mul (G.cpos i).ne' (pow_ne_zero _ (A.h_pos _).ne'), log_pow, add_comm]
  orbit := by
    intro t p hp hh
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hk := (hpr.dvd_iff_one_le_factorization (A.nonzero t).ne').mp
      (Nat.dvd_of_mem_primeFactors hp)
    rw [G.factors, BranchData.branch_val (G.pos t)] at hk
    rcases G.tame t p hpr (fun hd => hh (hb (hpr.mem_primeFactors hd G.bpos.ne'))) with
      ⟨hz,_⟩ | ⟨i,hi,he⟩
    · simp [hz] at hk
    · rw [sum_eq_single i (fun j _ hj => hi j hj) (by simp)] at hk
      exact ⟨i,hk,he⟩

/-- The field label need only preserve discriminants. It may be the class
of a non-Galois number field or, more generally, of a finite étale algebra. -/
def contactsOfLabels {κ : Type*} (G : Cover A ι m B) (hb : G.bad.primeFactors ⊆ bad)
    (f : τ → κ) (d : κ → ℕ) (hd : ∀ t, d (f t) = G.disc t) :
    Contacts A (d ∘ f) bad G.branch := by
  rw [show d ∘ f = G.disc from funext hd]
  exact contactsOfCover G hb

end BeyondBox.SpecializationFields
