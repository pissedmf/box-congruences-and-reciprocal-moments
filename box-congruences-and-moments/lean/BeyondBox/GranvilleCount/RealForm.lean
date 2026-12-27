module

public import BeyondBox.GranvilleCount.Forms
public import BeyondBox.GranvilleCount.Dilation
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Real charts of the homogenized polynomial
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped Topology

def realForm (f : ℤ[X]) (n : ℕ) (z : ℝ × ℝ) : ℝ := form f n z.1 z.2

def realPoly (f : ℤ[X]) : ℝ[X] := f.map (Int.castRingHom ℝ)

variable {f : ℤ[X]} {n : ℕ}

theorem form_affine (f : ℤ[X]) (n : ℕ) (x : ℝ) :
    form f n x 1 = (realPoly f).eval x := by
  rw [realPoly, eval_map, eval₂_eq_sum_range]
  simp only [form, one_pow, mul_one, Int.coe_castRingHom]

theorem first_chart (f : ℤ[X]) (n : ℕ) (hs : (realPoly f).Separable) :
    RegularChart (fun t : ℝ ↦ form f n t 1) := by
  simp_rw [form_affine]
  exact polynomial_regular hs

theorem reverse_zero (f : ℤ[X]) (hf : f ≠ 0) :
    form f f.natDegree (1:ℝ) 0 ≠ 0 := by
  have he := form_cast (R := ℝ) f f.natDegree (1,0)
  have hu := form_infinity (f := f) (n := f.natDegree) le_rfl
  have hn : f.coeff f.natDegree ≠ 0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hf
  change ((form f f.natDegree (1:ℤ) 0 : ℤ) : ℝ) =
    form f f.natDegree ((1:ℤ):ℝ) ((0:ℤ):ℝ) at he
  rw [hu, Int.cast_one, Int.cast_zero] at he
  rw [← he]
  exact_mod_cast hn

theorem reverse_succ (f : ℤ[X]) (t : ℝ) :
    form f (f.natDegree+1) 1 t = t * form f f.natDegree 1 t := by
  rw [form, form, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have ht := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show f.natDegree+1-i = f.natDegree-i+1 by omega, pow_succ]
  ring

/-- The only possible extra root from homogenizing is simple. In the other
chart away from zero the derivative of inversion is nonzero. -/
theorem reverse_chart (hf : f ≠ 0) (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree+1)
    (hs : (realPoly f).Separable) :
    RegularChart (fun t : ℝ ↦ form f n 1 t) := by
  refine ⟨by unfold form; fun_prop, ?_⟩
  intro t ht
  by_cases h0 : t = 0
  · subst t
    rcases (show n = f.natDegree ∨ n = f.natDegree + 1 by omega) with hn | hn
    · subst n
      exact False.elim (reverse_zero f hf ht)
    subst n
    have hdg : Differentiable ℝ (fun t : ℝ ↦ form f f.natDegree 1 t) := by
      unfold form
      fun_prop
    refine ⟨_, reverse_zero f hf, ?_⟩
    simp_rw [reverse_succ]
    simpa only [one_mul, zero_mul, add_zero] using!
      ((hasDerivAt_id' (0:ℝ)).mul (hdg 0).hasDerivAt)
  · have hform (x : ℝ) (hx : x ≠ 0) :
        form f n 1 x = x^n * form f n x⁻¹ 1 := by
      simpa only [one_div] using form_chart hd 1 x hx
    dsimp only at ht
    rw [hform t h0] at ht
    have hy := (mul_eq_zero.mp ht).resolve_left (pow_ne_zero n h0)
    obtain ⟨d,hd',hder⟩ := (first_chart f n hs).2 t⁻¹ hy
    have hdv := hder.comp t (hasDerivAt_inv h0)
    have hm := ((hasDerivAt_id' t).pow n).mul hdv
    simp only [Function.comp_apply, hy, mul_zero, zero_add] at hm
    refine ⟨_, ?_, hm.congr_of_eventuallyEq ?_⟩
    · exact mul_ne_zero (pow_ne_zero _ h0)
        (mul_ne_zero hd' (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ h0))))
    · filter_upwards [eventually_ne_nhds h0] with x hx
      exact hform x hx

theorem regular_form (hf : f ≠ 0) (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree+1)
    (hs : (realPoly f).Separable) : RegularForm (realForm f n) n where
  continuous := by unfold realForm form; fun_prop
  homogeneous := fun t z ↦ form_homogeneous hd t z.1 z.2
  xchart := reverse_chart hf hd hd' hs
  ychart := first_chart f n hs

end BeyondBox.GranvilleCount
