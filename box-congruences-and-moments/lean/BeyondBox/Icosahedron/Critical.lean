module

public import BeyondBox.Icosahedron.Discriminants
public import BeyondBox.Icosahedron.Cubic
public import BeyondBox.Icosahedron.Sextic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Exact multiplicity at a finite critical point
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron

variable {K : Type*} [Field K]

private theorem separable_of_resultant {p : K[X]} (h : p.natDegree ≠ 0)
    (hr : p.resultant p.derivative p.natDegree (p.natDegree - 1) ≠ 0) : p.Separable := by
  obtain ⟨a, b, _, _, e⟩ := exists_mul_add_mul_eq_C_resultant p p.derivative le_rfl
    (natDegree_derivative_le p) (Or.inl h)
  let r := p.resultant p.derivative p.natDegree (p.natDegree - 1)
  refine ⟨C (r⁻¹) * a, C (r⁻¹) * b, ?_⟩
  calc
    _ = C (r⁻¹) * (p * a + p.derivative * b) := by ring
    _ = 1 := by rw [e, ← map_mul, inv_mul_cancel₀ hr, map_one]

theorem separable_f (u v : K) (hF : F u v ≠ 0) : (fPoly u v).Separable := by
  apply separable_of_resultant (p := fPoly u v) (by rw [fPoly_deg]; decide)
  rw [fPoly_deg, show 5 - 1 = 4 by decide, resultant_f]
  exact pow_ne_zero _ hF

theorem separable_W (u : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hAB : A₀ u * B₀ u ≠ 0) : (WPoly u).Separable := by
  apply separable_of_resultant (p := WPoly u) (by rw [WPoly_deg _ h3]; decide)
  rw [WPoly_deg _ h3, show 6 - 1 = 5 by decide, resultant_W,
    show (786432 : K) = 3 * 2 ^ 18 by ring]
  obtain ⟨hA, hB⟩ := mul_ne_zero_iff.mp hAB
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h3 (pow_ne_zero _ h2)) (pow_ne_zero _ hA))
    (pow_ne_zero _ hB)

private theorem simple_deriv {p : K[X]} (hs : p.Separable) {x : K} (hx : p.eval x = 0) :
    p.derivative.eval x ≠ 0 := by
  obtain ⟨a, b, h⟩ := hs
  intro h'
  have e := congrArg (eval x) h
  simp [hx, h'] at e

theorem W_fibre (u v : K) : WPoly u =
    (fPoly u v).derivative * QPoly - fPoly u v * (QPoly : K[X]).derivative := by
  rw [WPoly_eq, fPoly_eq, derivative_add, derivative_C_mul]
  ring

theorem W_no_pole (u x : K) (h3 : (3 : K) ≠ 0) (hB : B₀ u ≠ 0)
    (hx : (WPoly u).eval x = 0) : Q x ≠ 0 := by
  intro hQ
  have h' : (QPoly : K[X]).derivative.eval x = 2 * x - 3 := by
    rw [QPoly, Q, derivative_add, map_sub, derivative_X_sq]
    simp
  rw [WPoly_eq, eval_sub, eval_mul, eval_QPoly, hQ, mul_zero, zero_sub, neg_eq_zero,
    eval_mul, eval_PPoly, h'] at hx
  rcases mul_eq_zero.mp hx with hP | hD
  · exact no_pole u 0 x hB (by rw [f_eq, hP, zero_mul, add_zero]) hQ
  · apply pow_ne_zero 3 h3
    have e : (3 : K) ^ 3 = 4 * Q x - (2*x - 3) ^ 2 := by unfold Q; ring
    rw [e, hQ, hD]
    ring

def criticalValue (u x : K) : K := -P u x / Q x

theorem critical_fibre (u x : K) (h3 : (3 : K) ≠ 0) (hB : B₀ u ≠ 0)
    (hx : (WPoly u).eval x = 0) :
    (fPoly u (criticalValue u x)).eval x = 0 ∧
      (fPoly u (criticalValue u x)).derivative.eval x = 0 := by
  have hQ := W_no_pole u x h3 hB hx
  have hf : (fPoly u (criticalValue u x)).eval x = 0 := by
    rw [eval_fPoly, f_eq, criticalValue, div_mul_cancel₀ _ hQ, add_neg_cancel]
  rw [W_fibre u (criticalValue u x), eval_sub, eval_mul, eval_mul, eval_QPoly, hf,
    zero_mul, sub_zero] at hx
  exact ⟨hf, (mul_eq_zero.mp hx).resolve_right hQ⟩

theorem critical_branch (u x : K) (h3 : (3 : K) ≠ 0) (hB : B₀ u ≠ 0)
    (hx : (WPoly u).eval x = 0) : F u (criticalValue u x) = 0 := by
  by_contra hF
  obtain ⟨h, h'⟩ := critical_fibre u x h3 hB hx
  exact simple_deriv (separable_f _ _ hF) h h'

/-- At a critical point the second derivative on its own fibre is a unit. -/
theorem critical_second (u x : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hAB : A₀ u * B₀ u ≠ 0) (hx : (WPoly u).eval x = 0) :
    (fPoly u (criticalValue u x)).derivative.derivative.eval x ≠ 0 := by
  intro h
  obtain ⟨h₀, h₁⟩ := critical_fibre u x h3 (mul_ne_zero_iff.mp hAB).2 hx
  apply simple_deriv (separable_W u h2 h3 hAB) hx
  rw [W_fibre u (criticalValue u x), map_sub, derivative_mul, derivative_mul]
  simp only [eval_sub, eval_add, eval_mul, h, h₀, h₁]
  ring

theorem critical_double (u x : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hAB : A₀ u * B₀ u ≠ 0) (hx : (WPoly u).eval x = 0) :
    (fPoly u (criticalValue u x)).rootMultiplicity x = 2 := by
  have hlow : 1 < (fPoly u (criticalValue u x)).rootMultiplicity x :=
    (one_lt_rootMultiplicity_iff_isRoot (fPoly_monic _ _).ne_zero).mpr
      (critical_fibre u x h3 (mul_ne_zero_iff.mp hAB).2 hx)
  refine le_antisymm (le_of_not_gt fun h => ?_) hlow
  exact critical_second u x h2 h3 hAB hx (isRoot_iterate_derivative_of_lt_rootMultiplicity h)

theorem multiple_critical (u v x : K) (hB : B₀ u ≠ 0)
    (h : 1 < (fPoly u v).rootMultiplicity x) :
    (WPoly u).eval x = 0 ∧ criticalValue u x = v := by
  obtain ⟨h₀, h₁⟩ := (one_lt_rootMultiplicity_iff_isRoot (fPoly_monic u v).ne_zero).mp h
  unfold IsRoot at h₀ h₁
  constructor
  · rw [W_fibre u v, eval_sub, eval_mul, eval_mul, h₀, h₁, zero_mul, zero_mul, sub_zero]
  · rw [eval_fPoly] at h₀
    apply (div_eq_iff (no_pole u v x hB h₀)).mpr
    rw [f_eq] at h₀
    linear_combination -h₀

end BeyondBox.Icosahedron
