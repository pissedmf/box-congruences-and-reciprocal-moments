module

public import BeyondBox.Size.Independent
public import BoxMoments.Scaling.Residue
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Reducing linear spaces over the coefficient field
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Size

variable {k K L : Type*} [Field k] [Field K] [Field L] {r W : ℕ}

open BoxMoments BoxMoments.Scaling

variable (D : Scale L) (A : Subfield L)

def ground : Subfield D.Res where
  carrier := {x | ∃ a : D.ring, (a:L) ∈ A ∧ D.red a = x}
  zero_mem' := ⟨0,A.zero_mem,map_zero _⟩
  one_mem' := ⟨1,A.one_mem,map_one _⟩
  add_mem' := by
    rintro x y ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,A.add_mem ha hb,map_add _ _ _⟩
  neg_mem' := by
    rintro x ⟨a,ha,rfl⟩
    exact ⟨-a,A.neg_mem ha,map_neg _ _⟩
  mul_mem' := by
    rintro x y ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a*b,A.mul_mem ha hb,map_mul _ _ _⟩
  inv_mem' := by
    rintro x ⟨a,ha,rfl⟩
    by_cases hz : D.red a = 0
    · exact ⟨0,A.zero_mem,by rw [hz,inv_zero,map_zero]⟩
    have he := (D.unit_iff a).mp hz
    have hv := he.high_inv
    rw [neg_zero] at hv
    refine ⟨D.inside hv,A.inv_mem ha,?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,show D.inside hv * a = 1 from Subtype.ext (inv_mul_cancel₀ he.nz),map_one]

def reduction (S : Submodule A L) : Submodule (ground D A) D.Res where
  carrier := {x | ∃ a : D.ring, (a:L) ∈ S ∧ D.red a = x}
  zero_mem' := ⟨0,S.zero_mem,map_zero _⟩
  add_mem' := by
    rintro x y ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,S.add_mem ha hb,map_add _ _ _⟩
  smul_mem' := by
    rintro ⟨x,a,ha,rfl⟩ y ⟨b,hb,rfl⟩
    exact ⟨a*b,S.smul_mem (⟨a,ha⟩ : A) hb,map_mul _ _ _⟩

variable {ι : Type*} [Fintype ι]

theorem normalize (c : ι → A) (hc : ∃ i, c i ≠ 0) :
    ∃ m : A, ∃ a : ι → D.ring,
      (∀ i, (a i : L) = (m:L) * c i) ∧ ∃ i, a i = 1 := by
  obtain ⟨i,hi⟩ := hc
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => D.ring.valuation (c j:L))
    ⟨i,mem_univ i⟩
  have hn : (c j : L) ≠ 0 := by
    intro hz
    have h := hj i (mem_univ i)
    rw [hz,Valuation.map_zero,nonpos_iff_eq_zero,D.ring.valuation.zero_iff] at h
    exact hi (Subtype.ext h)
  choose a ha using fun i => (D.ring.valuation_le_iff _ _).mp (hj i (mem_univ i))
  have he (i) : (a i:L) = (c j:L)⁻¹ * c i := by
    rw [← ha i,mul_comm (a i:L),inv_mul_cancel_left₀ hn]
  exact ⟨(c j)⁻¹,a,he,j,Subtype.ext ((he j).trans (inv_mul_cancel₀ hn))⟩

end BeyondBox.Size
