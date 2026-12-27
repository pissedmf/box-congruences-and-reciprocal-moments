module

public import BeyondBox.GranvilleCount.Forms
public import BeyondBox.GranvilleCount.Certificate
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The other affine chart and its simple roots
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped Topology

/-- The chart with unit first coordinate, including the point at infinity. -/
def turn (f : ℤ[X]) (n : ℕ) : ℤ[X] :=
  ∑ i ∈ range (f.natDegree+1), C (f.coeff i) * X^(n-i)

variable {f : ℤ[X]} {n : ℕ}

theorem turn_eval {R : Type*} [CommRing R] (f : ℤ[X]) (n : ℕ) (z : R) :
    ((turn f n).map (Int.castRingHom R)).eval z = form f n 1 z := by
  unfold turn form
  change evalRingHom z (mapRingHom (Int.castRingHom R) _) = _
  rw [_root_.map_sum,_root_.map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp

theorem direct_eval {R : Type*} [CommRing R] (f : ℤ[X]) (n : ℕ) (z : R) :
    (f.map (Int.castRingHom R)).eval z = form f n z 1 := by
  rw [eval_map, eval₂_eq_sum_range]
  simp only [form,one_pow,mul_one,Int.coe_castRingHom]

theorem turn_zero (hd : f.natDegree ≤ n) : (turn f n).eval 0 = f.coeff n := by
  have he := turn_eval f n (0:ℤ)
  have h : Int.castRingHom ℤ = RingHom.id ℤ := Subsingleton.elim _ _
  rwa [h, Polynomial.map_id, form_infinity hd] at he

theorem turn_leading (h : f ≠ 0) : form f f.natDegree (1:ℂ) 0 ≠ 0 := by
  have he : (((turn f f.natDegree).eval 0 : ℤ) : ℂ) = form f f.natDegree 1 0 := by
    simpa only [Int.cast_zero,Int.coe_castRingHom] using
      ((Polynomial.eval_map_apply (p := turn f f.natDegree) (Int.castRingHom ℂ) 0).symm.trans
      (turn_eval f f.natDegree ((Int.castRingHom ℂ) 0)))
  rw [← he, turn_zero le_rfl, coeff_natDegree]
  exact_mod_cast leadingCoeff_ne_zero.mpr h

theorem turn_next (f : ℤ[X]) (z : ℂ) :
    form f (f.natDegree+1) 1 z = z * form f f.natDegree 1 z := by
  rw [form, form, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have := mem_range.mp hi
  rw [show f.natDegree+1-i = f.natDegree-i+1 by omega,pow_succ]
  ring

theorem turn_deriv (f : ℤ[X]) (n : ℕ) (z : ℂ) :
    HasDerivAt (fun x ↦ form f n 1 x) ((complexPoly (turn f n)).derivative.eval z) z := by
  simpa only [complexPoly, turn_eval] using (complexPoly (turn f n)).hasDerivAt z

theorem ComplexSimple.turn (h : ComplexSimple f)
    (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree+1) :
    ComplexSimple (GranvilleCount.turn f n) := by
  intro z hz
  rw [complexPoly, turn_eval] at hz
  have hg := turn_deriv f n z
  by_cases h0 : z = 0
  · subst z
    rcases (show n = f.natDegree ∨ n = f.natDegree+1 by omega) with hn | hn
    · subst n
      exact False.elim (turn_leading h.source hz)
    subst n
    have h₁ := (hasDerivAt_id' (0:ℂ)).mul (turn_deriv f f.natDegree 0)
    simp only [one_mul,zero_mul,add_zero] at h₁
    simp_rw [turn_next] at hg
    rw [hg.unique h₁]
    exact turn_leading h.source
  · have he (t : ℂ) (ht : t ≠ 0) :
        form f n 1 t = t^n * (complexPoly f).eval t⁻¹ := by
      rw [complexPoly,direct_eval f n,form_chart hd 1 t ht,one_div]
    rw [he z h0] at hz
    have hy := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ h0)
    have hdv := ((complexPoly f).hasDerivAt z⁻¹).comp z (hasDerivAt_inv h0)
    have hm := ((hasDerivAt_id' z).pow n).mul hdv
    simp only [Function.comp_apply, hy, mul_zero, zero_add] at hm
    have hh : (fun t ↦ form f n 1 t) =ᶠ[𝓝 z]
        (fun t ↦ t^n * (complexPoly f).eval t⁻¹) := by
      filter_upwards [eventually_ne_nhds h0] with t ht
      exact he t ht
    rw [hg.unique (hm.congr_of_eventuallyEq hh)]
    exact mul_ne_zero (pow_ne_zero _ h0)
      (mul_ne_zero (h _ hy) (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ h0))))

end BeyondBox.GranvilleCount
