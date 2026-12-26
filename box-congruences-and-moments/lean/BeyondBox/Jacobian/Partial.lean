module

public import BeyondBox.Jacobian.Smooth

/-!
# Prescribing derivatives at algebraically independent elements

Extend the evaluation map sending uᵢ to uᵢ + ε wᵢ. The coefficient
of ε is the required derivation and it vanishes on the ground field.
-/

@[expose] public section

noncomputable section

open TrivSqZeroExt MvPolynomial Algebra
open scoped Classical

namespace BeyondBox.Jacobian

variable {ι K L : Type*} [Field K] [Field L] [CharZero K] [Algebra K L]
  {u : ι → L}

omit [CharZero K] in
theorem dual_evaluation (w : ι → L) (u : ι → L) (P : MvPolynomial ι K) :
    fst (aeval (fun i => (inl (u i) + inr (w i) : DualNumber L)) P) = aeval u P := by
  let v (i) := (inl (u i) + inr (w i) : DualNumber L)
  have h : (fstHom K L L).comp (aeval v) = (aeval u : MvPolynomial ι K →ₐ[K] L) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [v]
  exact DFunLike.congr_fun h P

set_option maxHeartbeats 500000 in
theorem partials (hu : AlgebraicIndependent K u) (w : ι → L) :
    ∃ D : Derivation ℤ L L, (∀ x, D (algebraMap K L x) = 0) ∧ ∀ i, D (u i) = w i := by
  let R := Algebra.adjoin K (Set.range u)
  let v (i) := (inl (u i) + inr (w i) : DualNumber L)
  let c : R →ₐ[K] DualNumber L := (aeval v).comp hu.aevalEquiv.symm.toAlgHom
  have hc (x : R) : fst (c x) = algebraMap R L x := by
    obtain ⟨P,rfl⟩ := hu.aevalEquiv.surjective x
    have hh : c (hu.aevalEquiv P) = aeval v P := by
      change aeval v (hu.aevalEquiv.symm (hu.aevalEquiv P)) = _
      rw [AlgEquiv.symm_apply_apply]
    rw [hh, hu.algebraMap_aevalEquiv]
    exact dual_evaluation w u P
  have : FormallySmooth R L := smooth_adjoin _
  obtain ⟨D,hD⟩ := extend_motion c.toRingHom hc
  refine ⟨D,fun x => ?_,fun i => ?_⟩
  · have hd : D (algebraMap R L (algebraMap K R x)) =
        snd (c (algebraMap K R x)) := hD _
    rw [c.commutes,TrivSqZeroExt.algebraMap_eq_inl',snd_inl] at hd
    exact hd
  · have hd : D (algebraMap R L (hu.aevalEquiv (X i))) =
        snd (c (hu.aevalEquiv (X i))) := hD _
    rw [hu.algebraMap_aevalEquiv,aeval_X] at hd
    change D (u i) = snd (aeval v (hu.aevalEquiv.symm (hu.aevalEquiv (X i)))) at hd
    rw [AlgEquiv.symm_apply_apply,aeval_X] at hd
    simpa [v] using hd

end BeyondBox.Jacobian
