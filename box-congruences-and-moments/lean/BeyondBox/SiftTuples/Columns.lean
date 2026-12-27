module

public import BeyondBox.SiftTuples.Factors
public import BeyondBox.SiftTuples.Coordinate
public import BeyondBox.SiftTuples.Projection

/-!
# Reordering coordinates and primes in the geometric model
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {ι : Type*} [Fintype ι]

private theorem split_product {U P : Finset ℕ} (h : U ⊆ P) (f : P → ℝ) :
    (∏ p : P, f p) =
    (∏ p : U, f ⟨p.val, h p.property⟩) *
    (∏ p : ↥(P \ U), f ⟨p.val, (mem_sdiff.mp p.property).1⟩) := by
  let g (p : ℕ) := if hp : p ∈ P then f ⟨p,hp⟩ else 1
  have hs (S : Finset ℕ) (hS : S ⊆ P) :
      (∏ p ∈ S, g p) = ∏ p : S, f ⟨p.val, hS p.property⟩ := by
    rw [← prod_attach S]
    exact prod_congr rfl fun p _ => by simp [g, hS p.property]
  have hh := prod_sdiff h (f := g)
  rw [hs _ sdiff_subset, hs _ h, hs _ (Subset.refl _), mul_comm] at hh
  exact hh.symm

variable {P : ι → Finset ℕ} {U : Finset ℕ} {C : ℕ}

/-- Regroup all the exponents in a common prime range into columns.
Unobserved exponents and the sign vector are kept separately. -/
def separate (h : ∀ i, U ⊆ P i) (C : ℕ) :
    (∀ i, Single (P i) C) ≃
    ((U → ι → Fin (C+1)) × (ι → Bool)) × (∀ i, Exps (P i \ U) C) where
  toFun x := ((fun p i => (x i).1 ⟨p.val, h i p.property⟩, fun i => (x i).2),
    fun i p => (x i).1 ⟨p.val, (mem_sdiff.mp p.property).1⟩)
  invFun z i := (fun p => if hp : p.val ∈ U then z.1.1 ⟨p.val, hp⟩ i
    else z.2 i ⟨p.val, mem_sdiff.mpr ⟨p.property, hp⟩⟩, z.1.2 i)
  left_inv x := by
    funext i
    refine Prod.ext (funext fun p => ?_) rfl
    dsimp only
    split <;> rfl
  right_inv z := by
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · funext p i
      simp [p.property]
    · funext i p
      simp [(mem_sdiff.mp p.property).2]

def evidenceLaw (U : Finset ℕ) (C : ℕ)
    (y : (U → ι → Fin (C+1)) × (ι → Bool)) : ℝ :=
  independent (fun p : U => column p.val C) y.1 * fairSigns y.2

def residualLaw (P : ι → Finset ℕ) (U : Finset ℕ) (C : ℕ)
    (z : ∀ i, Exps (P i \ U) C) : ℝ :=
  independent (fun i => geoLaw (P i \ U) C) z

theorem residualLaw_sum (P : ι → Finset ℕ) (U : Finset ℕ) (C : ℕ) :
    ∑ z, residualLaw P U C z = 1 := by
  unfold residualLaw
  rw [independent_total]
  simp [geoLaw_sum]

theorem separate_law (h : ∀ i, U ⊆ P i) (x : ∀ i, Single (P i) C) :
    independent (fun i => @singleLaw (P i) C) x =
    evidenceLaw U C (separate h C x).1 * residualLaw P U C (separate h C x).2 := by
  have hh (i : ι) : singleLaw (x i) =
      ((∏ p : U, geo (1 / (p.val : ℝ)) C ((separate h C x).1.1 p i)) * (1/2)) *
        geoLaw (P i \ U) C ((separate h C x).2 i) := by
    rw [singleLaw, geoLaw, split_product (h i)]
    unfold geoLaw
    dsimp only [separate, Equiv.coe_fn_mk]
    ring
  unfold independent
  simp_rw [hh]
  rw [prod_mul_distrib, prod_mul_distrib, prod_comm]
  rfl

end BeyondBox.SiftTuples
