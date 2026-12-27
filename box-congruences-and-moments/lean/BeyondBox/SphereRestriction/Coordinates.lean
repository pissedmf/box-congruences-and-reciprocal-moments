module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Analytic splitting and fibre coordinates at critical sites
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

section

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {z : E} {a b c : E → ℂ}

/-- Every nonvanishing germ has a holomorphic square root near the base point,
even if the value lies on the branch cut of the principal logarithm. -/
theorem analytic_square_root {f : E → ℂ} (hf : AnalyticAt ℂ f z) (hne : f z ≠ 0) :
    ∃ r : E → ℂ, AnalyticAt ℂ r z ∧ r z ≠ 0 ∧ ∀ᶠ t in 𝓝 z, r t ^ 2 = f t := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (f z) (by decide : 0 < (2:ℕ))
  have hr' : r ≠ 0 := by
    intro h
    exact hne (by rw [← hr, h]; norm_num)
  let g (t : E) := f t / f z
  have hg : AnalyticAt ℂ g z := hf.div_const
  have hg1 : g z = 1 := div_self hne
  have hm : g z ∈ Complex.slitPlane := by rw [hg1]; simp
  refine ⟨fun t => r * Complex.exp (Complex.log (g t) / 2), ?_,
    mul_ne_zero hr' (Complex.exp_ne_zero _), ?_⟩
  · exact analyticAt_const.mul ((hg.clog hm).div_const.cexp)
  · filter_upwards [hg.continuousAt.eventually_ne (show g z ≠ 0 by rw [hg1]; exact one_ne_zero)]
      with t ht
    rw [mul_pow, hr, sq, ← Complex.exp_add, add_halves, Complex.exp_log ht]
    exact mul_div_cancel₀ _ hne

/-- A fibrewise linear substitution with analytic coefficients and invertible
value at the base point. It splits the binary form as a product. -/
def HolomorphicSplit (z : E) (a b c : E → ℂ) : Prop :=
  ∃ A B C D : E → ℂ, AnalyticAt ℂ A z ∧ AnalyticAt ℂ B z ∧
    AnalyticAt ℂ C z ∧ AnalyticAt ℂ D z ∧ A z * D z - B z * C z ≠ 0 ∧
      ∀ᶠ t in 𝓝 z, ∀ x y : ℂ,
        a t*x^2 + 2*b t*x*y + c t*y^2 = (A t*x+B t*y)*(C t*x+D t*y)

private lemma split_pivot (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z)
    (hc : AnalyticAt ℂ c z) (hp : a z ≠ 0) (hd : b z^2 - a z*c z ≠ 0) :
    HolomorphicSplit z a b c := by
  let f (t : E) := b t^2 - a t*c t
  have hf : AnalyticAt ℂ f z := by unfold f; fun_prop
  obtain ⟨r, hr, hr0, hsq⟩ := analytic_square_root hf hd
  refine ⟨a, b+r, fun _ => 1, (b-r)/a, ha, hb.add hr, analyticAt_const,
    (hb.sub hr).div ha hp, ?_, ?_⟩
  · simp only [Pi.div_apply, Pi.sub_apply, Pi.add_apply, mul_one, mul_div_cancel₀ _ hp]
    intro h
    apply hr0
    linear_combination -h/2
  · filter_upwards [hsq, ha.continuousAt.eventually_ne hp] with t ht hat
    intro x y
    simp only [Pi.div_apply, Pi.sub_apply, Pi.add_apply, one_mul]
    unfold f at ht
    field_simp
    linear_combination y^2 * ht

private lemma shear_exists (u v w : ℂ) (h : v^2-u*w ≠ 0) :
    ∃ k : ℂ, u + 2*v*k + w*k^2 ≠ 0 := by
  by_contra! hall
  have hu : u = 0 := by simpa using hall 0
  have hv : v = 0 := by linear_combination ((hall 1) - (hall (-1)))/4
  exact h (by simp [hu, hv])

/-- Explicit two-dimensional holomorphic Morse factorization. The coefficients
may vary with both the site and arbitrarily many auxiliary parameters. -/
theorem holomorphic_split (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z)
    (hc : AnalyticAt ℂ c z) (hd : b z^2 - a z*c z ≠ 0) :
    HolomorphicSplit z a b c := by
  obtain ⟨k, hk⟩ := shear_exists _ _ _ hd
  let u (t : E) := a t + 2*b t*k + c t*k^2
  let v (t : E) := b t + c t*k
  have hu : AnalyticAt ℂ u z := by unfold u; fun_prop
  have hv : AnalyticAt ℂ v z := by unfold v; fun_prop
  have hdet : v z ^ 2 - u z * c z ≠ 0 := by
    rw [show v z ^ 2 - u z * c z = b z^2 - a z*c z by unfold v u; ring]
    exact hd
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hn, hs⟩ := split_pivot hu hv hc hk hdet
  refine ⟨fun t => A t - B t*k, B, fun t => C t - D t*k, D,
    by fun_prop, hB, by fun_prop, hD, ?_, ?_⟩
  · intro h
    apply hn
    linear_combination h
  · filter_upwards [hs] with t ht
    intro x y
    have h := ht x (y-k*x)
    unfold u v at h
    linear_combination h

end

section

open Filter
open scoped Topology

/-- Local analytic coordinates with an analytic inverse germ. -/
def LocalChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → E) (z : E) : Prop :=
  AnalyticAt ℂ f z ∧ ∃ g : E → E, AnalyticAt ℂ g (f z) ∧
    (∀ᶠ t in 𝓝 z, g (f t) = t) ∧ ∀ᶠ u in 𝓝 (f z), f (g u) = u

theorem chart_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : E → E} {z : E} (hf : AnalyticAt ℂ f z)
    (hinj : Function.Injective (fderiv ℂ f z)) : LocalChart f z := by
  let i : E ≃L[ℂ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℂ f z).toLinearMap hinj).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt f i.toContinuousLinearMap z := hf.hasStrictFDerivAt
  let U := hd.toOpenPartialHomeomorph f
  have hz : z ∈ U.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨hf, U.symm, ?_, hd.eventually_left_inverse, hd.eventually_right_inverse⟩
  obtain ⟨p, hp⟩ := hf
  refine (U.hasFPowerSeriesAt_symm hz hp (i := i) ?_).analyticAt
  apply (continuousMultilinearCurryFin1 ℂ E E).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← hp.fderiv_eq]
  rfl

/-- Two site coordinates and the auxiliary parameters. -/
abbrev Plane (P : Type*) := (ℂ × ℂ) × P

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {z : Plane P} {a b c : Plane P → ℂ}

/-- A linear substitution on the fibre, with coefficients that are allowed
to vary with both the fibre point and the parameters. -/
def fiberChange (A B C D : Plane P → ℂ) (t : Plane P) : Plane P :=
  ((A t*t.1.1+B t*t.1.2, C t*t.1.1+D t*t.1.2), t.2)

theorem change_chart {A B C D : Plane P → ℂ} (hz : z.1 = 0)
    (hA : AnalyticAt ℂ A z) (hB : AnalyticAt ℂ B z) (hC : AnalyticAt ℂ C z)
    (hD : AnalyticAt ℂ D z) (hn : A z * D z - B z * C z ≠ 0) :
    LocalChart (fiberChange A B C D) z := by
  let X := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) P)
  let Y := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) P)
  let W := ContinuousLinearMap.snd ℂ (ℂ × ℂ) P
  have hX : X z = 0 := congrArg Prod.fst hz
  have hY : Y z = 0 := congrArg Prod.snd hz
  have hder (x : Plane P) : fderiv ℂ (fiberChange A B C D) z x =
      ((A z*x.1.1+B z*x.1.2, C z*x.1.1+D z*x.1.2), x.2) := by
    have h₁ := (hA.differentiableAt.hasFDerivAt.mul X.hasFDerivAt).add
      (hB.differentiableAt.hasFDerivAt.mul Y.hasFDerivAt)
    have h₂ := (hC.differentiableAt.hasFDerivAt.mul X.hasFDerivAt).add
      (hD.differentiableAt.hasFDerivAt.mul Y.hasFDerivAt)
    have h := ((h₁.prodMk h₂).prodMk W.hasFDerivAt).fderiv
    have he := congrArg (fun L : Plane P →L[ℂ] Plane P => L x) h
    refine he.trans ?_
    change ((A z * X x + X z * fderiv ℂ A z x + (B z * Y x + Y z * fderiv ℂ B z x),
      C z * X x + X z * fderiv ℂ C z x + (D z * Y x + Y z * fderiv ℂ D z x)), W x) =
      ((A z * X x + B z * Y x, C z * X x + D z * Y x), W x)
    simp only [hX, hY, zero_mul, add_zero]
  apply chart_of_injective
  · exact (((hA.mul (X.analyticAt z)).add (hB.mul (Y.analyticAt z))).prod
      ((hC.mul (X.analyticAt z)).add (hD.mul (Y.analyticAt z)))).prod (W.analyticAt z)
  · intro x y h
    rw [hder, hder] at h
    simp only [Prod.mk.injEq] at h
    refine Prod.ext (Prod.ext ?_ ?_) h.2
    · apply mul_left_cancel₀ hn
      linear_combination D z * h.1.1 - B z * h.1.2
    · apply mul_left_cancel₀ hn
      linear_combination A z * h.1.2 - C z * h.1.1

/-- A holomorphic Taylor presentation at a translated critical site admits
coordinates `u,v` with `p = h + u*v`, fixing all parameters. -/
theorem product_coordinates {p : Plane P → ℂ} {h : P → ℂ} (hz : z.1 = 0)
    (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) (hc : AnalyticAt ℂ c z)
    (hd : b z^2 - a z*c z ≠ 0)
    (ht : ∀ᶠ t in 𝓝 z, p t = h t.2 + (a t*t.1.1^2 + 2*b t*t.1.1*t.1.2 + c t*t.1.2^2)) :
    ∃ U : Plane P → Plane P, LocalChart U z ∧ U z = z ∧ (∀ t, (U t).2 = t.2) ∧
      ∀ᶠ t in 𝓝 z, p t = h t.2 + (U t).1.1 * (U t).1.2 := by
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hn, hs⟩ := holomorphic_split ha hb hc hd
  refine ⟨fiberChange A B C D, change_chart hz hA hB hC hD hn, ?_, fun _ => rfl, ?_⟩
  · exact Prod.ext (by simp [fiberChange, hz]) rfl
  · filter_upwards [ht, hs] with t hp hq
    rw [hp, hq]
    rfl

end

end BeyondBox.SphereRestriction
