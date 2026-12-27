module

public import BeyondBox.SphereRestriction.Kernel
public import BeyondBox.SphereRestriction.ComplexForm
public import BeyondBox.SphereRestriction.Coordinates
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Holomorphic continuation of critical points in the coefficient parameters
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open MvPolynomial
open scoped Topology

variable {b : ℕ}

private lemma site_line (c : Coeff b) (x : UnitSite) (u : CPt) (r : ℂ) :
    HasDerivAt (fun t : ℂ => system b (base c x + t • ((u,r), 0)))
      (((fun i => (∑ j, (hessian c x i j : ℂ) * u j) -
        (r * x.val i + (dot x (gradient c x) : ℂ) * u i)), 2 * ∑ j, (x.val j : ℂ) * u j), 0)
      0 := by
  let y (t : ℂ) := liftReal x.val + t • u
  have hy (i : Fin 3) : HasDerivAt (fun t => y t i) (u i) 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℂ)).mul_const (u i)).const_add
      (liftReal x.val i)
  have hy0 : y 0 = liftReal x.val := by simp [y]
  let l (t : ℂ) := (dot x (gradient c x) : ℂ) + t * r
  have hl : HasDerivAt l r 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℂ)).mul_const r).const_add
      (dot x (gradient c x) : ℂ)
  have hG (i : Fin 3) : HasDerivAt (fun t => gradC (liftReal c) (y t) i)
      (∑ j, (hessian c x i j : ℂ) * u j) 0 := by
    have h := eval_deriv (x := y) hy (pderiv i (complexForm (liftReal c)))
    rw [hy0] at h
    simpa only [gradC, hessian, complexForm_real, pderiv_map, complex_eval, pderiv_comm i] using h
  have hQ : HasDerivAt (fun t => (∑ j, y t j ^ 2) - 1) (2 * ∑ j, (x.val j : ℂ) * u j) 0 := by
    have h := HasDerivAt.fun_sum (u := univ) (A := fun j t => y t j ^ 2)
      (A' := fun j => 2 * y 0 j * u j) (fun j _ => by simpa using! (hy j).pow 2)
    simpa only [Finset.mul_sum, hy0, liftReal, mul_assoc] using h.sub_const 1
  have hsite : HasDerivAt (fun t i => gradC (liftReal c) (y t) i - l t * y t i)
      (fun i => (∑ j, (hessian c x i j : ℂ) * u j) -
        (r * x.val i + (dot x (gradient c x) : ℂ) * u i)) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    simpa only [l, hy0, liftReal, zero_mul, add_zero] using! (hG i).sub (hl.mul (hy i))
  have h := (hsite.prodMk hQ).prodMk (hasDerivAt_const (0:ℂ) (liftReal c))
  change HasDerivAt (fun t : ℂ => ((fun i => gradC (liftReal c + t • (0:CPar b))
    (y t) i - l t*y t i, (∑ i, y t i ^ 2) - 1), liftReal c + t • (0:CPar b))) _ _
  simp only [smul_zero, add_zero]
  exact h

theorem Morse.system_injective {c : Coeff b} (hm : Morse c) (x : UnitSite)
    (hx : sphereGradient c x = 0) :
    Function.Injective (fderiv ℂ (system b) (base c x)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨⟨u,r⟩,w⟩ hw
  have h := (analytic_system (base c x)).differentiableAt.hasFDerivAt.hasLineDerivAt ((u,r),w)
  rw [hw] at h
  change HasDerivAt (fun t : ℂ => system b (base c x + t • ((u,r),w))) 0 0 at h
  have hz : w = 0 := by
    have hw' : HasDerivAt (fun t : ℂ => liftReal c + t • w) 0 0 :=
      (ContinuousLinearMap.snd ℂ (CPt × ℂ) (CPar b)).hasFDerivAt.comp_hasDerivAt 0 h
    have hd := ((hasDerivAt_id' (0:ℂ)).smul_const w).const_add (liftReal c)
    exact (by simpa using hd.unique hw')
  subst w
  have he := (site_line c x u r).unique h
  have h1 := congrArg (fun z : Ambient b => z.1.1) he
  have h2 := congrArg (fun z : Ambient b => z.1.2) he
  change 2 * (∑ j, (x.val j : ℂ) * u j) = 0 at h2
  have hk := hm.complex_kernel x hx u r ((mul_eq_zero.mp h2).resolve_left two_ne_zero) (by
    intro i
    have hi := sub_eq_zero.mp (congrFun h1 i)
    rw [hi, add_sub_cancel_right])
  rw [hk.1, hk.2]
  rfl

/-- The local complex critical site varies analytically with the coefficients.
The second complex unknown is the radial Lagrange multiplier. -/
theorem Morse.critical_branch {c : Coeff b} (hm : Morse c) (x : UnitSite)
    (hx : sphereGradient c x = 0) :
    ∃ F : CPar b → CPt × ℂ, AnalyticAt ℂ F (liftReal c) ∧
      F (liftReal c) = (liftReal x.val, (dot x (gradient c x) : ℂ)) ∧
      ∀ᶠ w in 𝓝 (liftReal c),
        (∑ j, (F w).1 j ^ 2) = 1 ∧ ∀ j, gradC w (F w).1 j = (F w).2 * (F w).1 j := by
  obtain ⟨_, g, hg, hl, hr⟩ := chart_of_injective (analytic_system (base c x))
    (hm.system_injective x hx)
  have he := hl.self_of_nhds
  rw [system_base hx] at hg hr he
  let incl : CPar b → Ambient b := fun w => (0,w)
  have hi : AnalyticAt ℂ incl (liftReal c) := analyticAt_const.prod analyticAt_id
  let F : CPar b → CPt × ℂ := fun w => (g (incl w)).1
  refine ⟨F, ((ContinuousLinearMap.fst ℂ (CPt × ℂ) (CPar b)).analyticAt _).comp
    (hg.comp hi), congrArg Prod.fst he, ?_⟩
  filter_upwards [hi.continuousAt.eventually hr] with w hw
  have hw' : (g (incl w)).2 = w := congrArg Prod.snd hw
  have hQ := congrArg (fun v : Ambient b => v.1.2) hw
  refine ⟨sub_eq_zero.mp hQ, fun j => ?_⟩
  have hG : gradC (g (incl w)).2 (F w).1 j - (F w).2 * (F w).1 j = 0 :=
    congrArg (fun v : Ambient b => v.1.1 j) hw
  rw [hw'] at hG
  exact sub_eq_zero.mp hG

end BeyondBox.SphereRestriction
