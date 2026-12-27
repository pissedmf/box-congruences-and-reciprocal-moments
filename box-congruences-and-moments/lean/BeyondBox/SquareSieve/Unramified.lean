module

public import BeyondBox.SquareSieve.Integral
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Henselian

/-!
# Trivial action on integral roots at good primes and at the denominator
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron SquareAlgebra IsLocalRing

namespace LocalRing

variable {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A]

local notation "π" => IsLocalRing.residue A

private theorem deriv_ne {k : Type*} [Field k] {f : k[X]} (hs : f.Separable)
    {x : k} (hx : f.eval x = 0) : f.derivative.eval x ≠ 0 := by
  intro h
  obtain ⟨a,b,e⟩ := hs
  have h' := congrArg (eval x) e
  simp [hx,h] at h'

variable (σ : A →+* A) (hσ : ∀ x : A, IsLocalRing.residue A (σ x) = IsLocalRing.residue A x)

include hσ in
private theorem fixed_root {f : A[X]} {x : A} (hf : f.map σ = f)
    (hx : f.eval x = 0) (h : (f.map π).derivative.eval (π x) ≠ 0) :
    σ x = x := by
  have h₁ : f.eval (σ x) = 0 := by rw [← hf,eval_map_apply,hx,map_zero]
  symm
  apply IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hx h₁
  · rw [← residue_ne_zero_iff_isUnit, not_ne_iff, map_sub, hσ, sub_self]
  · rwa [derivative_map,eval_map_apply,residue_ne_zero_iff_isUnit] at h

include hσ in
theorem good {d u v y : A} (h₁ : σ d = d) (h₂ : σ u = u) (h₃ : σ v = v)
    (hd : π d ≠ 0) (hr : R (π d) (π u) (π v) ≠ 0) (hy : scaled d u v y = 0) :
    σ y = y := by
  have hu := (residue_ne_zero_iff_isUnit _).mp hd
  obtain ⟨a,rfl⟩ := (show d ∣ u from hu.dvd)
  obtain ⟨b,rfl⟩ := (show d ^ 3 ∣ v from (hu.pow 3).dvd)
  obtain ⟨x,rfl⟩ := (show d ∣ y from hu.dvd)
  rw [map_mul,h₁] at h₂
  rw [map_mul,map_pow,h₁] at h₃
  have ha := mul_left_cancel₀ hu.ne_zero h₂
  have hb := mul_left_cancel₀ (pow_ne_zero 3 hu.ne_zero) h₃
  rw [map_mul,map_mul,map_pow] at hr
  have hF : F (π a) (π b) ≠ 0 := by
    rw [R_eq _ _ _ hd,mul_div_cancel_left₀ _ hd,mul_div_cancel_left₀ _ (pow_ne_zero _ hd)] at hr
    exact (mul_ne_zero_iff.mp hr).2
  have hx : (fPoly a b).eval x = 0 := by
    have he := congrArg (eval x) (scaled_comp d a b)
    rw [eval_comp,eval_mul,eval_X,eval_C,eval_scaled,hy,eval_mul,eval_C] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hu.ne_zero)
  have hk : (fPoly a b).map π = fPoly (π a) (π b) := map_fPoly _ _ _
  rw [map_mul,h₁]
  congr 1
  apply fixed_root σ hσ (f := fPoly a b) (by rw [map_fPoly,ha,hb]) hx
  rw [hk]
  apply deriv_ne (separable_f _ _ hF)
  rw [← hk, eval_map_apply,hx,map_zero]

/-- If the scaled root reduces to zero, D actually divides it in the
valuation ring. Otherwise the reciprocal chart would force V to vanish. -/
theorem denominator_dvd {d u v y : A}
    (hv : π v ≠ 0) (hy : π y = 0) (he : scaled d u v y = 0) : d ∣ y := by
  by_cases hy0 : y = 0
  · rw [hy0]; exact dvd_zero _
  obtain ⟨z,h | h⟩ := ValuationRing.cond d y
  · exact ⟨z,h.symm⟩
  by_cases hz : π z ≠ 0
  · rw [← h]
    obtain ⟨z',hz'⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit _).mp hz)
    exact ⟨z',by rw [mul_assoc,hz',mul_one]⟩
  have hz' := not_ne_iff.mp hz
  let w := y^3 + u*y^2 - (6*u*y*z + 10*(y*z)^2)*y + v +
    (-u^2*y*z^2 + 12*u*y^2*z^3 + 25*y^3*z^4 - 3*v*z) +
    u^3*z^2 + 24*u^2*y*z^3 + 27*u*y^2*z^4 - 24*y^3*z^5 + 9*v*z^2
  have hw : y ^ 2 * w = 0 := by
    rw [← he, ← h]
    unfold w scaled
    ring
  have hw' := (mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ hy0)
  have hv' : π v = 0 := by simpa [w,hy,hz'] using congrArg π hw'
  exact (hv hv').elim

include hσ in
theorem denominator {d u v y : A}
    (h₁ : σ d = d) (h₂ : σ u = u) (h₃ : σ v = v) (h₀ : d ≠ 0)
    (hd : π d = 0) (hr : R 0 (π u) (π v) ≠ 0) (hy : scaled d u v y = 0) :
    σ y = y := by
  have hs := denominator_simple hr
  by_cases hy' : π y = 0
  · obtain ⟨x,rfl⟩ := denominator_dvd hs.unit_v hy' hy
    have hx : (affinePoly d u v).eval x = 0 := by
      rw [← eval_scaled,scaledPoly_eq] at hy
      exact (mul_eq_zero.mp hy).resolve_left (pow_ne_zero _ h₀)
    have hmap : (affinePoly d u v).map π = leadingQuad (π u) (π v) := by
      simp [affinePoly,affine,hd,leadingQuad,QPoly,Q]
      ring
    rw [map_mul,h₁]
    congr 1
    apply fixed_root σ hσ (f := affinePoly d u v) (by simp [affinePoly,affine,h₁,h₂,h₃]) hx
    rw [hmap]
    apply deriv_ne hs.quad
    rw [← hmap, eval_map_apply,hx,map_zero]
  · rw [← eval_scaled] at hy
    refine fixed_root σ hσ (f := scaledPoly d u v) (by rw [map_scaled,h₁,h₂,h₃]) hy ?_
    have hmap : (scaledPoly d u v).map π = X ^ 2 * leadingCubic (π u) (π v) := by
      simp [scaledPoly,scaled,hd,leadingCubic]
      ring
    have hy₁ : (leadingCubic (π u) (π v)).eval (π y) = 0 := by
      have hy₂ : ((scaledPoly d u v).map π).eval (π y) = 0 := by
        rw [eval_map_apply, hy,map_zero]
      rw [hmap,eval_mul,eval_pow,eval_X] at hy₂
      exact (mul_eq_zero.mp hy₂).resolve_left (pow_ne_zero _ hy')
    rw [hmap,derivative_mul,eval_add,eval_mul,eval_mul,hy₁,mul_zero,zero_add,eval_pow,eval_X]
    exact mul_ne_zero (pow_ne_zero _ hy') (deriv_ne hs.cubic hy₁)

end LocalRing

end BeyondBox.SquareSieve
