module

public import BeyondBox.StructuredEnergy.Scale
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# A homogeneous obstruction to a polynomial path on the image of a difference curve
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {P Q U V : K[X]} {t : K} {H A B : K[X][Y]}

private theorem correction_constant {R : K[X][Y]}
    (hQ : 0 < Q.natDegree) (hc : (Q.natDegree : K) ≠ 0)
    (hH : H.natDegree < Q.natDegree) (hR : R.natDegree ≤ Q.natDegree)
    (he : (U.map C).comp (scale H) - R = scale A * scale (source Q t)) :
    (scale A).natDegree = 0 := by
  by_contra ha
  obtain ⟨hd,hf⟩ := scale_source_degree hQ t
  have hz : scale (source Q t) ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd
    exact hQ.ne hd
  have ha₀ : scale A ≠ 0 := fun h => ha (by rw [h,natDegree_zero])
  have hg := natDegree_sub_le ((U.map C).comp (scale H)) R
  rw [he,natDegree_mul ha₀ hz,hd] at hg
  have hu : Q.natDegree < ((U.map C).comp (scale H)).natDegree := by omega
  have hl := congrArg leadingCoeff he
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree (hR.trans_lt hu)),
    leadingCoeff_mul,hf] at hl
  rw [natDegree_comp, natDegree_map_eq_of_injective C_injective] at hu
  have hU : U.natDegree ≠ 0 := by intro h; rw [h,zero_mul] at hu; omega
  have hS : (scale H).natDegree ≠ 0 := by intro h; rw [h,mul_zero] at hu; omega
  have hU₀ : U ≠ 0 := fun h => hU (by rw [h,natDegree_zero])
  have hS₀ : scale H ≠ 0 := fun h => hS (by rw [h,natDegree_zero])
  rw [leadingCoeff_comp hS, leadingCoeff_map_of_injective C_injective,
    natDegree_map_eq_of_injective C_injective] at hl
  have hdiv : (X ^ Q.natDegree - 1 : K[X]) ∣
      C U.leadingCoeff * (scale H).leadingCoeff ^ U.natDegree :=
    ⟨(scale A).leadingCoeff * C Q.leadingCoeff, hl.trans (by ring)⟩
  have hunit : IsUnit (C U.leadingCoeff) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hU₀))
  have hsq := (X_pow_sub_one_separable_iff.mpr hc).squarefree
  have hdvd := (hsq.dvd_pow_iff_dvd hU).mp (hunit.dvd_mul_left.mp hdiv)
  have hle := natDegree_le_of_dvd hdvd (leadingCoeff_ne_zero.mpr hS₀)
  have hdeg : (X ^ Q.natDegree - 1 : K[X]).natDegree = Q.natDegree := by
    simpa using natDegree_X_pow_sub_C (n := Q.natDegree) (1:K)
  rw [hdeg] at hle
  exact (scale_degree hH).not_ge hle

/-- The data supplied by Lüroth and the integral closedness of a smooth
affine curve, with the common parameter reduced by monic division. -/
structure Pullback (P Q : K[X]) (t : K) where
  U : K[X]
  V : K[X]
  H : K[X][Y]
  A : K[X][Y]
  B : K[X][Y]
  reduced : H.natDegree < Q.natDegree
  first : (U.map C).comp H - C P = A * source Q t
  second : (V.map C).comp H - P.map C = B * source Q t

private theorem mapped_eval (P : K[X]) (a : K) :
    (P.map C).map (evalRingHom a) = P := by
  rw [Polynomial.map_map]
  have h : (evalRingHom a).comp C = RingHom.id K := by ext; simp
  rw [h,Polynomial.map_id]

theorem Pullback.specialize (L : Pullback P Q t)
    (hk : P.natDegree ≤ Q.natDegree) (hQ : 0 < Q.natDegree)
    (hc : (Q.natDegree : K) ≠ 0) (a : K) :
    ∃ (h : K[X]) (b c : K),
      L.U.comp h - P = C b * (Q.comp (C a * X) - Q + C t) ∧
      L.V.comp h - P.comp (C a * X) = C c * (Q.comp (C a * X) - Q + C t) := by
  have h₁ := congrArg scale L.first
  have h₂ := congrArg scale L.second
  rw [_root_.map_sub, _root_.map_mul, scale_comp, scale_const] at h₁
  rw [_root_.map_sub, _root_.map_mul, scale_comp, scale_mapped] at h₂
  have ha := correction_constant hQ hc L.reduced (by
    rw [natDegree_map_eq_of_injective C_injective]; exact hk) h₁
  have hb := correction_constant hQ hc L.reduced (by
    rw [natDegree_comp, natDegree_C_mul_X _ X_ne_zero, mul_one,
      natDegree_map_eq_of_injective C_injective]; exact hk) h₂
  rw [eq_C_of_natDegree_eq_zero ha, scale_source] at h₁
  rw [eq_C_of_natDegree_eq_zero hb, scale_source] at h₂
  have h₁' := congrArg (Polynomial.map (evalRingHom a)) h₁
  have h₂' := congrArg (Polynomial.map (evalRingHom a)) h₂
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_comp,
    map_C, map_X, mapped_eval, coe_evalRingHom, eval_X, eval_C] at h₁' h₂'
  exact ⟨_,_,_,h₁',h₂'⟩

/-- The diagonal forces U−V to be constant. The axis then forces P to
depend affinely on Q. This handles equal degrees without branch expansions. -/
theorem Pullback.affine (L : Pullback P Q t)
    (hP : 0 < P.natDegree) (hk : P.natDegree ≤ Q.natDegree)
    (hc : (Q.natDegree : K) ≠ 0) :
    ∃ a b : K, P = C a * Q + C b := by
  obtain ⟨h,b,c,h₁,h₂⟩ := L.specialize hk (hP.trans_le hk) hc 1
  simp only [map_one, one_mul, comp_X, sub_self, zero_add] at h₁ h₂
  have hz : h.natDegree ≠ 0 := by
    intro he
    have he' : P = L.U.comp h - C b * C t := by rw [← h₁]; ring
    rw [he', ← _root_.map_mul] at hP
    rw [natDegree_sub_C, natDegree_comp, he, mul_zero] at hP
    exact lt_irrefl _ hP
  have hsub : (L.U - L.V).comp h = C (b*t - c*t) := by
    rw [sub_comp, _root_.map_sub, _root_.map_mul, _root_.map_mul, ← h₁, ← h₂]
    ring
  have hdeg := congrArg natDegree hsub
  rw [natDegree_comp,natDegree_C] at hdeg
  have hUV := eq_C_of_natDegree_eq_zero ((mul_eq_zero.mp hdeg).resolve_right hz)
  obtain ⟨g,d,e,h₃,h₄⟩ := L.specialize hk (hP.trans_le hk) hc 0
  simp only [map_zero, zero_mul, comp_zero] at h₃ h₄
  let w := (L.U-L.V).coeff 0
  have hw : L.U.comp g - L.V.comp g = C w := by rw [← sub_comp, hUV, C_comp]
  refine ⟨d-e,w + P.eval 0 - (d-e)*(Q.eval 0+t),?_⟩
  rw [show C (d-e) = C d - C e by rw [_root_.map_sub], _root_.map_sub,
    _root_.map_add, _root_.map_mul, _root_.map_add, _root_.map_sub, ← hw]
  linear_combination -h₃ + h₄

end BeyondBox.StructuredEnergy
