module

public import BeyondBox.SphereRestriction.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.LinearCombination

/-!
# The spherical Hessian, second derivatives and the Lagrange system
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

section

variable {b : ℕ}

lemma dot_comm (x y : Point) : dot x y = dot y x := by
  unfold dot
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma dot_unit (x : UnitSite) : dot x x = 1 := by
  simpa only [dot, sq] using x.property

lemma dot_self_pos {u : Point} (hu : u ≠ 0) : 0 < dot u u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  unfold dot
  exact sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i, mem_univ i, mul_self_pos.mpr hi⟩

lemma sphereHessian_vector_smul (c : Coeff b) (x u : Point) (r : ℝ) :
    sphereHessian c x (r • u) = r • sphereHessian c x u := by
  unfold sphereHessian
  rw [← project_smul]
  congr 1
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  simp only [mul_left_comm r]

/-- The unit-vector form of the Morse condition rules out every nonzero
tangent kernel vector. -/
theorem Morse.trivial_kernel {c : Coeff b} (hm : Morse c) (x : UnitSite)
    (hx : sphereGradient c x = 0) (u : Point) (ht : dot x u = 0)
    (hu : sphereHessian c x u = 0) : u = 0 := by
  by_contra hne
  have hp := dot_self_pos hne
  let r := (Real.sqrt (dot u u))⁻¹
  have hsq : r^2 * dot u u = 1 := by
    unfold r
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hunit : ∑ i, ((r • u : Point) i)^2 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    simpa only [dot, sq] using hsq
  refine hm x ⟨r • u, hunit⟩ ?_ hx ?_
  · exact (dot_smul x u r).trans (by rw [ht, mul_zero])
  · exact (sphereHessian_vector_smul c x u r).trans (by rw [hu, smul_zero])

/-- Injectivity of the Lagrange multiplier system at a Morse critical site. -/
theorem Morse.bordered_kernel {c : Coeff b} (hm : Morse c) (x : UnitSite)
    (hx : sphereGradient c x = 0) (u : Point) (r : ℝ) (ht : dot x u = 0)
    (hu : ∀ i, (∑ j, hessian c x i j * u j) - dot x (gradient c x) * u i = r * x.val i) :
    u = 0 ∧ r = 0 := by
  have he : (fun i => (∑ j, hessian c x i j * u j) - dot x (gradient c x) * u i) =
      r • x.val := funext hu
  have hz : u = 0 := by
    apply hm.trivial_kernel x hx u ht
    unfold sphereHessian
    rw [he, project_smul]
    have hzero : project x.val x.val = 0 := by
      ext i
      simp [project, dot_unit]
    rw [hzero, smul_zero]
  refine ⟨hz, ?_⟩
  have hd := congrArg (dot x.val) he
  rw [dot_smul, dot_unit, mul_one] at hd
  subst u
  simpa [dot] using hd.symm

/-- The same Jacobian remains injective after complexification. -/
theorem Morse.complex_kernel {c : Coeff b} (hm : Morse c) (x : UnitSite)
    (hx : sphereGradient c x = 0) (u : Fin 3 → ℂ) (r : ℂ)
    (ht : ∑ j, (x.val j : ℂ) * u j = 0)
    (hu : ∀ i, (∑ j, (hessian c x i j : ℂ) * u j) -
      (dot x (gradient c x) : ℂ) * u i = r * (x.val i : ℂ)) : u = 0 ∧ r = 0 := by
  have hr := hm.bordered_kernel x hx (fun i => (u i).re) r.re
    (by simpa [dot, Complex.re_sum] using congrArg Complex.re ht)
    (fun i => by simpa [Complex.re_sum] using congrArg Complex.re (hu i))
  have hi := hm.bordered_kernel x hx (fun i => (u i).im) r.im
    (by simpa [dot, Complex.im_sum] using congrArg Complex.im ht)
    (fun i => by simpa [Complex.im_sum] using congrArg Complex.im (hu i))
  exact ⟨funext fun i => Complex.ext (congrFun hr.1 i) (congrFun hi.1 i), Complex.ext hr.2 hi.2⟩

end

section

open MvPolynomial

/-- Chain rule for a polynomial along a differentiable curve, using formal
partial derivatives. -/
theorem eval_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {x : 𝕜 → Fin 3 → 𝕜}
    {v : Fin 3 → 𝕜} {t : 𝕜} (hx : ∀ i, HasDerivAt (fun s => x s i) (v i) t)
    (p : MvPolynomial (Fin 3) 𝕜) :
    HasDerivAt (fun s => eval (x s) p) (∑ i, eval (x t) (pderiv i p) * v i) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add, add_mul, sum_add_distrib]
    exact hp.add hq
  | mul_X p j hp =>
    have hi (i : Fin 3) : eval (x t) (pderiv i (p * X j)) * v i =
        eval (x t) (pderiv i p) * v i * x t j +
          (if j = i then eval (x t) p * v j else 0) := by
      by_cases h : j = i
      · subst i
        simp
        ring
      · rw [pderiv_mul, pderiv_X_of_ne h]
        simp [h]
        ring
    simp_rw [hi]
    simp only [map_mul, eval_X, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_mul]
    exact hp.mul (hx j)

private lemma dot_deriv {x y : ℝ → Point} {u v : Point} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (u i) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (v i) t) :
    HasDerivAt (fun s => dot (x s) (y s)) (dot u (y t) + dot (x t) v) t := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (A := fun i s => x s i * y s i) (fun i _ => (hx i).mul (hy i))

theorem surface_velocity {x : ℝ → Point} {u : Point} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (u i) t)
    (hs : ∀ s, dot (x s) (x s) = 1) : dot (x t) u = 0 := by
  have h := dot_deriv (x := x) (y := x) hx hx
  rw [show (fun s => dot (x s) (x s)) = fun _ => 1 from funext hs] at h
  have he := h.unique (hasDerivAt_const t 1)
  rw [dot_comm u] at he
  linarith

private lemma dot_sub (x y z : Point) : dot x (y-z) = dot x y - dot x z := by
  simp [dot, mul_sub, sum_sub_distrib]

/-- On any twice-differentiable spherical path, the second derivative at a
critical point equals the quadratic form of the projected Hessian. -/
theorem surface_second_deriv {b : ℕ} (c : Coeff b) {x v : ℝ → Point}
    {a : Point} {t : ℝ} (hs : ∀ s, dot (x s) (x s) = 1)
    (hx : ∀ s i, HasDerivAt (fun r => x r i) (v s i) s)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (a i) t)
    (hc : sphereGradient c (x t) = 0) :
    HasDerivAt (deriv (fun s => eval (x s) (polynomial c)))
      (dot (v t) (sphereHessian c (x t) (v t))) t := by
  let g (s : ℝ) := gradient c (x s)
  let H (i : Fin 3) := ∑ j, hessian c (x t) i j * v t j
  let r := dot (x t) (g t)
  have hh (i : Fin 3) : HasDerivAt (fun s => g s i) (H i) t := by
    have h := eval_deriv (x := x) (hx t) (pderiv i (polynomial c))
    simpa only [g, gradient, H, hessian, pderiv_comm i] using h
  have he : deriv (fun s => eval (x s) (polynomial c)) = fun s => dot (v s) (g s) := by
    ext s
    rw [dot_comm]
    exact (eval_deriv (x := x) (hx s) (polynomial c)).deriv
  have ht (s : ℝ) : dot (x s) (v s) = 0 := surface_velocity (hx s) hs
  have ha : dot (v t) (v t) + dot (x t) a = 0 := by
    have h := dot_deriv (x := x) (y := v) (hx t) hv
    rw [show (fun s => dot (x s) (v s)) = fun _ => 0 from funext ht] at h
    exact h.unique (hasDerivAt_const t 0)
  have hg : g t = r • x t := by
    ext i
    exact sub_eq_zero.mp (congrFun hc i)
  have heq : dot (v t) (sphereHessian c (x t) (v t)) = dot a (g t) + dot (v t) H := by
    let U := H - r • v t
    change dot (v t) (U - dot (x t) U • x t) = _
    rw [dot_sub, dot_smul, dot_comm (v t) (x t), ht, mul_zero, sub_zero, hg, dot_smul,
      dot_comm a (x t)]
    unfold U
    rw [dot_sub, dot_smul]
    linear_combination -r * ha
  rw [he, heq]
  exact dot_deriv (x := v) (y := g) hv hh

end

end BeyondBox.SphereRestriction
