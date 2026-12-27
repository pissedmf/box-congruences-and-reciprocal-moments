module

public import BeyondBox.SparseApplications.Lift
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Every affine point has a parameter, including the singular points
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.SparseApplications

namespace Geometric

variable {ι K : Type*} [Field K] {V : Set (ι → K)} {P : ι → K[X]}

theorem integral (hP : Nonconstant P) :
    (MvPolynomial.aeval P : MvPolynomial ι K →ₐ[K] K[X]).toRingHom.IsIntegral := by
  let φ : MvPolynomial ι K →+* K[X] := (MvPolynomial.aeval P).toRingHom
  let _ := φ.toAlgebra
  have hc (a : K) : IsIntegral (MvPolynomial ι K) (C a) := by
    have he : algebraMap (MvPolynomial ι K) K[X] (MvPolynomial.C a) = C a :=
      MvPolynomial.aeval_C P a
    rw [← he]
    exact isIntegral_algebraMap
  have hx : IsIntegral (MvPolynomial ι K) (X : K[X]) := by
    obtain ⟨j,hj⟩ := hP
    have hn := ne_zero_of_natDegree_gt hj
    let f := P j * C (P j).leadingCoeff⁻¹
    have hm : f.Monic := monic_mul_leadingCoeff_inv hn
    have hd : f.natDegree ≠ 0 := by
      unfold f
      rwa [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hn)),
        ← Nat.pos_iff_ne_zero]
    refine IsIntegral.of_aeval_monic_of_isIntegral_coeff (hm.map C)
      (by rw [hm.natDegree_map]; exact hd) ?_ ?_
    · rw [eval_map]
      change IsIntegral _ (f.comp X)
      rw [comp_X]
      have he : algebraMap (MvPolynomial ι K) K[X] (MvPolynomial.X j) = P j :=
        MvPolynomial.aeval_X P j
      unfold f
      rw [← he]
      exact isIntegral_algebraMap.mul (hc _)
    intro i
    rw [coeff_map]
    exact hc _
  intro f
  change IsIntegral (MvPolynomial ι K) f
  induction f using Polynomial.induction_on' with
  | add f g hf hg => exact hf.add hg
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    exact (hc a).mul (hx.pow n)

variable [IsAlgClosed K]

theorem has_zero (I : Ideal K[X]) (h : I ≠ ⊤) : ∃ t : K, ∀ f ∈ I, eval t f = 0 := by
  let g := Submodule.IsPrincipal.generator I
  have ht : ∃ t, g.eval t = 0 := by
    by_cases hz : g = 0
    · exact ⟨0,by simp [hz]⟩
    apply IsAlgClosed.eval_surjective _ 0
    intro hd
    have hc := eq_C_of_natDegree_eq_zero hd
    have hn : g.coeff 0 ≠ 0 := by
      intro h0
      exact hz (hc.trans (by rw [h0,map_zero]))
    apply h
    rw [← Ideal.span_singleton_generator I]
    exact Ideal.span_singleton_eq_top.mpr (show IsUnit g by
      rw [hc]
      exact (isUnit_iff_ne_zero.mpr hn).map C)
  obtain ⟨t,ht⟩ := ht
  refine ⟨t,fun f hf => ?_⟩
  obtain ⟨q,hq⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hf
  rw [hq,eval_mul,ht,zero_mul]

theorem onto (hV : Curve V) (hP : Path V P) (x : ι → K) (hx : x ∈ V) :
    ∃ t, atPoint P t = x := by
  let φ : MvPolynomial ι K →+* K[X] := (MvPolynomial.aeval P).toRingHom
  let I := RingHom.ker (MvPolynomial.eval x)
  have hker : RingHom.ker φ ≤ I := fun Q hQ => (dense hV hP Q).mp hQ x hx
  have hp : I.map φ ≠ ⊤ := by
    rw [ne_eq,Ideal.map_eq_top_iff_of_ker_le φ hker (integral hP.1)]
    exact RingHom.ker_ne_top _
  obtain ⟨t,ht⟩ := has_zero _ hp
  refine ⟨t,funext fun j => ?_⟩
  have he : MvPolynomial.X j - MvPolynomial.C (x j) ∈ I := by
    rw [show I = RingHom.ker (MvPolynomial.eval x) from rfl,RingHom.mem_ker]
    simp
  have h := ht _ (Ideal.mem_map_of_mem φ he)
  change eval t (MvPolynomial.aeval P (MvPolynomial.X j - MvPolynomial.C (x j))) = 0 at h
  simpa [atPoint,sub_eq_zero] using h

end Geometric

end BeyondBox.SparseApplications
