module

public import BeyondBox.Mixed.Descent

/-!
# The geometric norm hypersurface over the prime field

The formula uses the complete set of geometric roots, in any order.
No irreducibility assumption is needed.
-/

@[expose] public section

noncomputable section

open Finset Matrix MvPolynomial
open scoped Classical

namespace BeyondBox.Mixed

variable {p d : ℕ} [Fact p.Prime] {ι : Type*}
  {L : Type*} [Field L] [Algebra (ZMod p) L] [CharP L p]
  {f : Polynomial (ZMod p)} {t : ZMod p}

def level (e : Fin d ≃ f.rootSet L) (t : ZMod p) :=
  equation (vandermonde (values e)) 0 (algebraMap (ZMod p) L t)

theorem fixed (e : Fin d ≃ f.rootSet L) (t : ZMod p) :
    (level e t).map (frobenius L p) = level e t := by
  obtain ⟨π,hπ⟩ := permutes e
  have hc : frobenius L p (algebraMap (ZMod p) L t) = algebraMap (ZMod p) L t :=
    DFunLike.congr_fun (RingHom.ext_zmod
      ((frobenius L p).comp (algebraMap (ZMod p) L)) (algebraMap (ZMod p) L)) t
  rw [level,equation,map_sub,map_C,hc,map_prod]
  congr 1
  refine Eq.trans ?_ (Equiv.prod_comp π (row (vandermonde (values e)) 0))
  exact prod_congr rfl fun i _ => by simp [row,vandermonde_apply,hπ]

theorem model (e : Fin d ≃ f.rootSet L) (t : ZMod p) :
    ∃ Q : MvPolynomial (Fin d) (ZMod p), Q.totalDegree ≤ d ∧
      Q.map (algebraMap (ZMod p) L) = level e t := by
  obtain ⟨Q,hQ⟩ := descend _ (fixed e t)
  refine ⟨Q,?_,hQ⟩
  have h : (level e t).totalDegree ≤ d := by
    simpa [level] using degree (vandermonde (values e)) 0 (algebraMap (ZMod p) L t)
  rw [← hQ,totalDegree,support_map_of_injective _ (algebraMap (ZMod p) L).injective] at h
  exact h

omit [CharP L p] in
theorem vandermonde_full (e : Fin d ≃ f.rootSet L) : Full (vandermonde (values e)) := by
  have hin : Function.Injective (values e) :=
    fun _ _ h => e.injective (Subtype.ext h)
  exact ⟨_,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (det_vandermonde_ne_zero_iff.mpr hin))⟩

def norm (e : Fin d ≃ f.rootSet L) (z : Fin d → ZMod p) : L :=
  ∏ i, ∑ j, algebraMap (ZMod p) L (z j) * values e i ^ j.val

omit [CharP L p] in
theorem norm_level (e : Fin d ≃ f.rootSet L) {Q : MvPolynomial (Fin d) (ZMod p)}
    (hq : Q.map (algebraMap (ZMod p) L) = level e t) (z : Fin d → ZMod p) :
    eval z Q = 0 ↔ norm e z = algebraMap (ZMod p) L t := by
  let φ := algebraMap (ZMod p) L
  have he : φ (eval z Q) = norm e z - φ t := by
    rw [map_eval,hq,level,evaluation]
    simp [norm,Matrix.mulVec,dotProduct,vandermonde_apply,φ,mul_comm]
  rw [← map_eq_zero_iff φ φ.injective,he,sub_eq_zero]

omit [CharP L p] in
theorem norm_rigid (e : Fin d ≃ f.rootSet L) {Q : MvPolynomial (Fin d) (ZMod p)}
    (hq : Q.map (algebraMap (ZMod p) L) = level e t) (ht : t ≠ 0)
    (u : Fin d → Polynomial L)
    (h : eval₂Hom (Polynomial.C.comp (algebraMap (ZMod p) L)) u Q = 0) :
    ∀ i, (u i).natDegree = 0 := by
  have h' : eval₂Hom (Polynomial.C.comp (RingHom.id L)) u (level e t) = 0 := by
    rw [← hq,coe_eval₂Hom,eval₂_map]
    exact h
  exact rigid (vandermonde_full e) ((map_ne_zero_iff _ (algebraMap (ZMod p) L).injective).mpr ht)
    _ _ h'

end BeyondBox.Mixed
