module

public import BeyondBox.FibreFamily.Simple

/-!
# Partial derivatives on a pure transcendental field and their separable lifts
-/

@[expose] public section

noncomputable section

open Finset TrivSqZeroExt MvPolynomial Algebra BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.FibreFamily

variable {ι k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L]

open scoped IntermediateField.algebraAdjoinAdjoin nonZeroDivisors in
theorem rational_smooth {u : ι → F}
    (hg : IntermediateField.adjoin k (Set.range u) = ⊤) :
    FormallySmooth (Algebra.adjoin k (Set.range u)) F := by
  let R := Algebra.adjoin k (Set.range u)
  let E := IntermediateField.adjoin k (Set.range u)
  have : FormallySmooth R E :=
    FormallySmooth.of_isLocalization (nonZeroDivisors _)
  have hs : Function.Surjective (Algebra.ofId E F) := by
    intro x
    refine ⟨⟨x,?_⟩,rfl⟩
    rw [show E = ⊤ from hg]
    exact IntermediateField.mem_top
  have : FormallySmooth E F :=
    .of_equiv (AlgEquiv.ofBijective (Algebra.ofId E F) ⟨(Algebra.ofId E F).injective,hs⟩)
  exact .comp R E F

set_option maxHeartbeats 500000 in
theorem rational_active {u : ι → F} (hu : AlgebraicIndependent k u)
    (hg : IntermediateField.adjoin k (Set.range u) = ⊤) (I : Finset ι) :
    Active u I := by
  intro i _
  let R := Algebra.adjoin k (Set.range u)
  let w (j : ι) := if j = i then (1:F) else 0
  let v (j) := (inl (u j) + inr (w j) : DualNumber F)
  let c : R →ₐ[k] DualNumber F := (aeval v).comp hu.aevalEquiv.symm.toAlgHom
  have hc (x : R) : fst (c x) = algebraMap R F x := by
    obtain ⟨P,rfl⟩ := hu.aevalEquiv.surjective x
    have hh : c (hu.aevalEquiv P) = aeval v P := by
      change aeval v (hu.aevalEquiv.symm (hu.aevalEquiv P)) = _
      rw [AlgEquiv.symm_apply_apply]
    rw [hh,hu.algebraMap_aevalEquiv]
    exact dual_evaluation w u P
  have : FormallySmooth R F := rational_smooth hg
  obtain ⟨D,hD⟩ := extend_motion c.toRingHom hc
  refine ⟨D,fun j _ => ?_⟩
  have hd : D (algebraMap R F (hu.aevalEquiv (X j))) =
      snd (c (hu.aevalEquiv (X j))) := hD _
  rw [hu.algebraMap_aevalEquiv,aeval_X] at hd
  change D (u j) = snd (aeval v (hu.aevalEquiv.symm (hu.aevalEquiv (X j)))) at hd
  rw [AlgEquiv.symm_apply_apply,aeval_X] at hd
  simpa [v] using hd

theorem Active.smooth (L : Type) [Field L] [Algebra F L] [FormallySmooth F L]
    {z : ι → F} {I : Finset ι} (h : Active z I) :
    Active (fun j => algebraMap F L (z j)) I := by
  intro i hi
  obtain ⟨D,hD⟩ := h i hi
  let f := algebraMap F L
  let c : F →+* DualNumber L := {
    toFun x := inl (f x) + inr (f (D x))
    map_one' := by simp
    map_zero' := by simp
    map_add' x y := by simp only [map_add,inl_add,inr_add]; abel
    map_mul' x y := by
      apply TrivSqZeroExt.ext
      · simp
      simp only [DualNumber.snd_mul,fst_add,snd_add,fst_inl,snd_inl,snd_inr,fst_inr,
        Derivation.leibniz,map_add,smul_eq_mul,map_mul,add_zero,zero_add]
      ring }
  have hc (x : F) : fst (c x) = algebraMap F L x := by simp [c,f]
  obtain ⟨B,hB⟩ := extend_motion c hc
  refine ⟨B,fun j hj => ?_⟩
  rw [hB]
  simp [c,hD _ hj,apply_ite]

end BeyondBox.FibreFamily
