module

public import BeyondBox.SphereRestriction.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Complex polynomial measurements and the holomorphic Lagrange system
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open MvPolynomial
open scoped Topology

abbrev CPt := Fin 3 → ℂ
abbrev CPar (b : ℕ) := Fin (coeffDim b) → ℂ
abbrev Ambient (b : ℕ) := (CPt × ℂ) × CPar b

variable {b : ℕ}

def liftReal {ι : Type*} (x : ι → ℝ) : ι → ℂ := fun i => x i

def complexForm (w : CPar b) : MvPolynomial (Fin 3) ℂ :=
  ∑ i, C (w i) * MvPolynomial.map Complex.ofRealHom (basisMonomial b i)

lemma complexForm_real (c : Coeff b) :
    complexForm (liftReal c) = MvPolynomial.map Complex.ofRealHom (polynomial c) := by
  simp [polynomial, complexForm, liftReal]

lemma complex_eval (x : Point) (p : Poly) :
    eval (liftReal x) (MvPolynomial.map Complex.ofRealHom p) = (eval x p : ℂ) :=
  (MvPolynomial.map_eval Complex.ofRealHom x p).symm

def gradC (w : CPar b) (x : CPt) (j : Fin 3) : ℂ :=
  eval x (pderiv j (complexForm w))

def system (b : ℕ) (v : Ambient b) : Ambient b :=
  ((fun i => gradC v.2 v.1.1 i - v.1.2 * v.1.1 i, (∑ i, v.1.1 i ^ 2) - 1), v.2)

def base (c : Coeff b) (x : UnitSite) : Ambient b :=
  ((liftReal x.val, dot x (gradient c x)), liftReal c)

lemma system_base {c : Coeff b} {x : UnitSite} (hx : sphereGradient c x = 0) :
    system b (base c x) = (0, liftReal c) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · funext i
    change gradC (liftReal c) (liftReal x.val) i - (dot x.val (gradient c x.val) : ℂ) *
        (x.val i : ℂ) = 0
    rw [gradC, complexForm_real, pderiv_map, complex_eval]
    exact_mod_cast (show eval x.val (pderiv i (polynomial c)) - dot x.val (gradient c x.val) *
      x.val i = 0 from congrFun hx i)
  · change (∑ i, (x.val i : ℂ)^2) - 1 = 0
    exact_mod_cast sub_eq_zero.mpr x.property

lemma analytic_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {y : E → CPt} {z : E} (hy : ∀ i, AnalyticAt ℂ (fun t => y t i) z)
    (p : MvPolynomial (Fin 3) ℂ) : AnalyticAt ℂ (fun t => eval (y t) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp => simp only [map_mul, eval_X]; exact hp.mul (hy j)

lemma analytic_system (z : Ambient b) : AnalyticAt ℂ (system b) z := by
  have hY (j : Fin 3) : AnalyticAt ℂ (fun v : Ambient b => v.1.1 j) z := by
    exact ((ContinuousLinearMap.proj (R := ℂ) j).analyticAt _).comp
      (((ContinuousLinearMap.fst ℂ CPt ℂ).analyticAt z.1).comp
        ((ContinuousLinearMap.fst ℂ (CPt × ℂ) (CPar b)).analyticAt z))
  have hlambda : AnalyticAt ℂ (fun v : Ambient b => v.1.2) z :=
    ((ContinuousLinearMap.snd ℂ CPt ℂ).analyticAt z.1).comp
      ((ContinuousLinearMap.fst ℂ (CPt × ℂ) (CPar b)).analyticAt z)
  have hw := (ContinuousLinearMap.snd ℂ (CPt × ℂ) (CPar b)).analyticAt z
  have hW (j : Fin (coeffDim b)) : AnalyticAt ℂ (fun v : Ambient b => v.2 j) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (coeffDim b) => ℂ) j).analyticAt _).comp hw
  have hG (j : Fin 3) : AnalyticAt ℂ (fun v : Ambient b => gradC v.2 v.1.1 j) z := by
    simp only [gradC, complexForm, map_sum, pderiv_C_mul, map_mul, eval_C]
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      (hW k).mul (analytic_eval (y := fun v : Ambient b => v.1.1) hY _)
  have hQ : AnalyticAt ℂ (fun v : Ambient b => (∑ i, v.1.1 i ^ 2) - 1) z := by fun_prop
  exact ((AnalyticAt.pi (fun i => (hG i).sub (hlambda.mul (hY i)))).prod hQ).prod hw

end BeyondBox.SphereRestriction
