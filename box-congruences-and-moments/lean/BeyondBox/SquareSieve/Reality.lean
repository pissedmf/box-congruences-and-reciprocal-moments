module

public import BeyondBox.SquareSieve.Labels

/-!
# All complex embeddings of the specialised splitting field are real
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron

variable {x : Triple}

theorem Labels.real (L : Labels x)
    (h : ∃ s : Finset ℝ, s.card = 5 ∧ ∀ z ∈ s,
      f ((x.2.1 : ℝ) / x.1) ((x.2.2 : ℝ) / (x.1 : ℝ) ^ 3) z = 0) :
    totallyRealPart.fixingSubgroup ≤ L.rep.ker := by
  obtain ⟨s,hc,hs⟩ := h
  let M := (poly ℂ x).roots.toFinset
  have hsub : s.image Complex.ofReal ⊆ M := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [show M = (poly ℂ x).roots.toFinset from rfl,Multiset.mem_toFinset,
      mem_roots (show poly ℂ x ≠ 0 from (fPoly_monic _ _).ne_zero),IsRoot]
    rw [← poly_map Complex.ofRealHom,← Complex.ofRealHom_eq_coe,eval_map_apply]
    change Complex.ofRealHom ((fPoly _ _).eval z) = 0
    rw [eval_fPoly,axisU,axisV,hs _ hz, map_zero]
  have he : M = s.image Complex.ofReal := by
    symm
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_image_of_injective _ Complex.ofReal_injective,hc]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq (fPoly_deg _ _))
  intro g hg
  apply (L.ker g).mpr
  intro i
  apply (totallyRealPart.mem_fixingSubgroup_iff g).mp hg
  intro φ
  have hi : φ (L.root i) ∈ M := by
    have h₀ : (poly ClosureQ x).Splits := IsAlgClosed.splits _
    have h₁ := h₀.roots_map_of_injective φ.injective
    rw [poly_map] at h₁
    rw [show M = (poly ℂ x).roots.toFinset from rfl,Multiset.mem_toFinset,h₁,Multiset.mem_map]
    exact ⟨L.root i,(L.roots _).mpr ⟨i,rfl⟩,rfl⟩
  rw [he] at hi
  obtain ⟨z,_,hz⟩ := mem_image.mp hi
  rw [← hz]
  exact Complex.conj_ofReal _

end BeyondBox.SquareSieve
