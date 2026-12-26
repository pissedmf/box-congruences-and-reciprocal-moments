module

public import BeyondBox.Pairs.Reweight

/-!
# Enumerating each squarefree product by its actual prime factors
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open BeyondBox.Pairs.Fourier Divisor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Buckets

variable (D : Buckets ι) (n : ι → ℕ)

def group (m : ℕ) (j : ι) := D.primes j ∩ m.primeFactors

def counts (m : ℕ) (j : ι) := (D.group m j).card

def supported (m : ℕ) := ∀ p ∈ m.primeFactors, ∃ j, p ∈ D.primes j

def enumerate (m : ℕ) (j : ι) : Fin (D.counts m j) ≃ ↥(D.group m j) :=
  (D.group m j).equivFin.symm

def list (m : ℕ) : D.Sample (D.counts m) :=
  fun j i => ⟨(D.enumerate m j i).val,(mem_inter.mp (D.enumerate m j i).property).1⟩

variable {m : ℕ}

omit [DecidableEq ι] in
theorem injective (m : ℕ) : Function.Injective (D.picked (D.counts m) (D.list m)) := by
  rintro ⟨j,i⟩ ⟨k,l⟩ h
  change (D.enumerate m j i).val = (D.enumerate m k l).val at h
  obtain rfl : j = k := D.separate _ _ _
    (mem_inter.mp (D.enumerate m j i).property).1
    (h.symm ▸ (mem_inter.mp (D.enumerate m k l).property).1)
  rw [(D.enumerate m j).injective (Subtype.ext h)]

omit [DecidableEq ι] in
theorem available (hs : D.supported m) :
    univ.image (D.picked (D.counts m) (D.list m)) = m.primeFactors := by
  ext p
  constructor
  · intro h
    obtain ⟨⟨j,i⟩,_,rfl⟩ := mem_image.mp h
    exact (mem_inter.mp (D.enumerate m j i).property).2
  intro hp
  obtain ⟨j,hj⟩ := hs p hp
  let P : ↥(D.group m j) := ⟨p,mem_inter.mpr ⟨hj,hp⟩⟩
  obtain ⟨i,hi⟩ := (D.enumerate m j).surjective P
  exact mem_image.mpr ⟨⟨j,i⟩,mem_univ _,congrArg Subtype.val hi⟩

omit [DecidableEq ι] in
theorem ordered (hs : D.supported m) (hm : Squarefree m) : D.represented (D.counts m) m := by
  refine ⟨D.list m,D.injective m,?_⟩
  have he := Nat.prod_primeFactors_of_squarefree hm
  rwa [← D.available hs,prod_image (D.injective m).injOn] at he

end Buckets

end BeyondBox.Pairs
