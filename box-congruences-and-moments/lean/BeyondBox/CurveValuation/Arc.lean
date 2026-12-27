module

public import BeyondBox.CurveValuation.Regular
public import BoxMoments.Curves.Specialize
public import BeyondBox.CurveValuation.Conjugate
public import BeyondBox.CurveValuation.Smooth

@[expose] public section

noncomputable section

section

/-!
# Specializing a pointed path while preserving a nonconstant first coordinate
-/

open Polynomial Finset BoxMoments.Curves
open scoped Classical

namespace BeyondBox.CurveValuation

variable {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]

theorem changeCoefficients {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (u : Fin 2 → R[X]) (P : Plane K) :
    (MvPolynomial.aeval u (P.map (algebraMap K R))).map φ.toRingHom =
      MvPolynomial.aeval (fun i => (u i).map φ.toRingHom) (P.map (algebraMap K S)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C,MvPolynomial.aeval_C,algebraMap_eq,map_C,
      MvPolynomial.map_C,MvPolynomial.aeval_C,algebraMap_eq]
    exact congrArg C (φ.commutes a)
  | add _ _ hp hq => rw [map_add,map_add,Polynomial.map_add,hp,hq,map_add,map_add]
  | mul_X _ i hp =>
    rw [map_mul,map_mul,Polynomial.map_mul,hp,map_mul,map_mul,MvPolynomial.map_X,
      MvPolynomial.aeval_X,MvPolynomial.map_X,MvPolynomial.aeval_X]

/-- The finite-type specialization argument of BoxMoments.Curves.specialize
with the prescribed starting point carried through the same homomorphism. -/
theorem specialize (M : Type) [Field M] [Algebra K M] [IsAlgClosed M]
    (P : Plane K) (x : Fin 2 → K) (p : Fin 2 → L[X]) (hp : 0 < (p 0).natDegree)
    (hx : ∀ i, (p i).eval 0 = algebraMap K L (x i))
    (he : MvPolynomial.aeval p (P.map (algebraMap K L)) = 0) :
    ∃ u : Fin 2 → M[X], 0 < (u 0).natDegree ∧ (∀ i, (u i).eval 0 = algebraMap K M (x i)) ∧
      MvPolynomial.aeval u (P.map (algebraMap K M)) = 0 := by
  let t := insert (p 0).leadingCoeff⁻¹ (univ.biUnion fun i => (p i).coeffs)
  let A := Algebra.adjoin K (t : Set L)
  have : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite t.finite_toSet
  have hm (y : L) (hy : y ∈ t) : y ∈ A := Algebra.subset_adjoin hy
  choose a ha using fun i => lift_to_subalgebra A (p i) (fun _ h =>
    hm _ (mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)))
  have hf : Function.Injective A.val.toRingHom := Subtype.val_injective
  have hi : MvPolynomial.aeval a (P.map (algebraMap K A)) = 0 := by
    apply Polynomial.map_injective _ hf
    rw [changeCoefficients A.val,show (fun i => (a i).map A.val.toRingHom) = p from funext ha,
      Polynomial.map_zero]
    exact he
  have hz (i) : (a i).coeff 0 = algebraMap K A (x i) := by
    apply hf
    rw [← coeff_map,ha,coeff_zero_eq_eval_zero,hx]
    exact (A.val.commutes _).symm
  obtain ⟨φ⟩ := point (K := K) M A
  refine ⟨fun i => (a i).map φ.toRingHom,?_,?_,?_⟩
  · have hu : IsUnit ((a 0).coeff (p 0).natDegree) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨_,hm _ (mem_insert_self _ _)⟩,?_⟩
      apply hf
      rw [_root_.map_mul,_root_.map_one]
      change A.val.toRingHom _ * (p 0).leadingCoeff⁻¹ = 1
      rw [← coeff_map,ha,coeff_natDegree,mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr
        (ne_zero_of_natDegree_gt hp))]
    apply hp.trans_le
    apply le_natDegree_of_ne_zero
    rw [coeff_map]
    exact (hu.map φ.toRingHom).ne_zero
  · intro i
    rw [← coeff_zero_eq_eval_zero,coeff_map,hz]
    exact φ.commutes _
  rw [← changeCoefficients φ,hi,Polynomial.map_zero]

end BeyondBox.CurveValuation

end

section

/-!
# A pointed smooth motion over any field containing the Taylor coefficients
-/

open MvPolynomial BeyondBox.Jet BeyondBox.Eliminant
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F E : Type} [Field F] [Field E]

structure Arc (F : Type) [Field F] where
  x : Fin 2 → F
  z : Fin 2 → PowerSeries F
  H : Plane F
  constant : ∀ i, PowerSeries.constantCoeff (z i) = x i
  active : PowerSeries.coeff 1 (z 0) ≠ 0
  unit : eval x (pderiv 1 H) ≠ 0
  equation : aeval z H = 0

theorem eval_change (φ : F →+* E) (x : Fin 2 → F) (P : Plane F) :
    φ (eval x P) = eval (φ ∘ x) (P.map φ) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eval_C,map_C,eval_C]
  | add _ _ h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X _ i h => rw [map_mul,map_mul,h,map_mul,map_mul,map_X,eval_X,eval_X]; rfl

theorem arc_change (φ : F →+* E) (z : Fin 2 → PowerSeries F) (P : Plane F) :
    PowerSeries.map φ (aeval z P) = aeval (PowerSeries.map φ ∘ z) (P.map φ) :=
  MvPolynomial.map_aeval_eq_aeval_map φ _ (constants φ) _ _

namespace Arc

variable (T : Arc F)

def chart : Chart F :=
  let h := expand T.x T.H
  { x := T.x
    H := T.H
    A := h.choose
    B := h.choose_spec.choose
    unit := h.choose_spec.choose_spec.2.symm ▸ T.unit
    identity := by
      have ht : eval T.x T.H = 0 := by rw [← atConstant T.constant,T.equation,map_zero]
      exact (show T.H = T.H - C (eval T.x T.H) by rw [ht,map_zero,sub_zero]).trans
        h.choose_spec.choose_spec.1 }

def map (φ : F →+* E) : Arc E where
  x := φ ∘ T.x
  z := PowerSeries.map φ ∘ T.z
  H := T.H.map φ
  constant i := by rw [Function.comp_apply,mapConstant,T.constant]; rfl
  active := by
    rw [Function.comp_apply,PowerSeries.coeff_map]
    exact (map_ne_zero_iff _ φ.injective).mpr T.active
  unit := by
    rw [pderiv_map,← eval_change]
    exact (map_ne_zero_iff _ φ.injective).mpr T.unit
  equation := by rw [← arc_change,T.equation,map_zero]

def HasPath {L : Type} [Field L] (φ : F →+* L) : Prop :=
    ∃ p : Fin 2 → Polynomial L, 0 < (p 0).natDegree ∧
      (∀ i, (p i).eval 0 = φ (T.x i)) ∧ aeval p (T.H.map φ) = 0

theorem parametrized [Algebra F E] [IsAlgClosed E] [IsGalois F E]
    {L : Type} [Field L] (φ : F →+* L) (hp : T.HasPath φ) :
    ∃ (u : Fin 2 → Polynomial E) (w : PowerSeries E), Nonempty (Series.Parameter u w) ∧
      (∀ i, Polynomial.aeval w (u i) = PowerSeries.map (algebraMap F E) (T.z i)) ∧
      (∀ i n, (u i).coeff n ∈ Set.range (algebraMap F E)) := by
  let := φ.toAlgebra
  obtain ⟨p,hd,hx,hf⟩ := hp
  obtain ⟨q,hq,hy,he⟩ := specialize E T.H T.x p hd hx hf
  let S := T.map (algebraMap F E)
  obtain ⟨u,w,⟨h⟩,hz,_⟩ := normalize S.chart S.z S.constant S.equation S.active q hq hy he
  refine ⟨u,w,⟨h⟩,hz,canonical F h ?_⟩
  intro i n
  rw [hz]
  exact ⟨PowerSeries.coeff n (T.z i),(PowerSeries.coeff_map _ _ _).symm⟩

end Arc

end BeyondBox.CurveValuation

end
