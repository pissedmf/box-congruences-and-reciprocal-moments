module

public import BeyondBox.SphereRestriction.Graph
public import BeyondBox.SphereRestriction.Branch

/-!
# A parameter-preserving product normal form on the complex sphere
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open MvPolynomial
open scoped Topology

variable {b : ℕ}

private lemma bil_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : E → Bil} {u v : E → CPt} {z : E}
    (hh : ∀ i j, AnalyticAt ℂ (fun t => H t i j) z)
    (hu : ∀ i, AnalyticAt ℂ (fun t => u t i) z)
    (hv : ∀ i, AnalyticAt ℂ (fun t => v t i) z) :
    AnalyticAt ℂ (fun t => bil (H t) (u t) (v t) / 2) z := by
  unfold bil
  fun_prop

private lemma binary_eval {H : Bil} {r a b p h : ℂ} {u v : CPt}
    (he : 2 * (p - h) = bil (adjusted H r) (a • u + b • v) (a • u + b • v)) :
    p = h + (bil (adjusted H r) u u / 2 * a^2 + 2*(bil (adjusted H r) u v / 2)*a*b +
       bil (adjusted H r) v v / 2 * b^2) := by
  rw [bil_left, bil_right, bil_right, bil_symm H r v u] at he
  linear_combination he/2

/-- A moving graph chart and a parameter-preserving analytic change of its two
free coordinates. Both the centre and the coordinates are constructed from a
real spherical Morse critical point. -/
def ProductChart (c : Coeff b) (x : UnitSite) : Prop :=
    let z : Plane (CPar b) := (0,liftReal c)
    ∃ (q : CPar b → CPt) (y : Plane (CPar b) → CPt) (U : Plane (CPar b) → Plane (CPar b)),
      AnalyticAt ℂ q (liftReal c) ∧ AnalyticAt ℂ y z ∧ q (liftReal c) = liftReal x.val ∧
      (∀ w, y (0,w) = q w) ∧
      SphereChart (liftReal c) q y ∧
      (∀ᶠ t in 𝓝 z, ∑ i, y t i ^ 2 = 1) ∧
      LocalChart U z ∧ U z = z ∧ (∀ t, (U t).2 = t.2) ∧
      ∀ᶠ t in 𝓝 z, eval (y t) (complexForm t.2) =
        eval (q t.2) (complexForm t.2) + (U t).1.1 * (U t).1.2

theorem Morse.normal_form {c : Coeff b} (hm : Morse c) (x : UnitSite)
    (hx : sphereGradient c x = 0) :
    ProductChart c x := by
  unfold ProductChart
  let z : Plane (CPar b) := (0,liftReal c)
  obtain ⟨F, hF, hF0, hsys⟩ := hm.critical_branch x hx
  let q (w : CPar b) := (F w).1
  let X (t : Plane (CPar b)) := q t.2
  let r (t : Plane (CPar b)) := (F t.2).2
  have hq : AnalyticAt ℂ q (liftReal c) :=
    ((ContinuousLinearMap.fst ℂ CPt ℂ).analyticAt _).comp hF
  have hw : AnalyticAt ℂ (fun t : Plane (CPar b) => t.2) z :=
    (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (CPar b)).analyticAt z
  have hr : AnalyticAt ℂ r z :=
    ((ContinuousLinearMap.snd ℂ CPt ℂ).analyticAt _).comp (hF.comp (f := fun t : Plane (CPar b) => t.2) (x := z) hw)
  have hX (i : Fin 3) : AnalyticAt ℂ (fun t => X t i) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticAt _).comp (hq.comp (f := fun t : Plane (CPar b) => t.2) (x := z) hw)
  have he : X z = liftReal x.val := congrArg Prod.fst hF0
  have hr0 : r z = (dot x (gradient c x) : ℂ) := congrArg Prod.snd hF0
  have hsys' : ∀ᶠ t in 𝓝 z,
      (∑ j, (X t j)^2) = 1 ∧ ∀ j, gradC t.2 (X t) j = r t * X t j :=
    hw.continuousAt.eventually hsys
  obtain ⟨u, v, hu, hv, hp, hs, hfree⟩ :=
    sphere_graph (z := z) (X := X) rfl hX (hsys'.mono fun _ ht => ht.1)
  let y := moved X u v
  have hFirst : AnalyticAt ℂ (fun t : Plane (CPar b) => t.1.1) z :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp
      ((ContinuousLinearMap.fst ℂ (ℂ × ℂ) (CPar b)).analyticAt z)
  have hSecond : AnalyticAt ℂ (fun t : Plane (CPar b) => t.1.2) z :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp
      ((ContinuousLinearMap.fst ℂ (ℂ × ℂ) (CPar b)).analyticAt z)
  have hy (i : Fin 3) : AnalyticAt ℂ (fun t => y t i) z := by
    simp only [y, moved, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hy0 (w : CPar b) : y (0,w) = q w := by simp [y, moved, X]
  have hcoeff (j : Fin (coeffDim b)) : AnalyticAt ℂ (fun t : Plane (CPar b) => t.2 j) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (coeffDim b) => ℂ) j).analyticAt _).comp hw
  obtain ⟨H, ha, ht, hh⟩ := TaylorMatrix.family (w := fun t => t.2) hX hy hcoeff
    (show y z = X z from hy0 _)
  have hHz (i j) : H z i j + H z j i = (hessian c x i j : ℂ) := by
    rw [hh, he]
    change eval (liftReal x.val) (pderiv i (pderiv j (complexForm (liftReal c)))) = _
    rw [complexForm_real, pderiv_map, pderiv_map, complex_eval]
    rfl
  let B (t) := adjusted (H t) (r t)
  have hB (i j) : AnalyticAt ℂ (fun t => B t i j) z := by
    unfold B adjusted
    by_cases h : i = j
    · simp only [ite_eq_left h]
      exact ((ha i j).add (ha j i)).sub hr
    · simp only [ite_eq_right h, sub_zero]
      exact (ha i j).add (ha j i)
  rw [he] at hp
  have hdisc : (bil (B z) (u z) (v z) / 2)^2 -
      (bil (B z) (u z) (u z)/2) * (bil (B z) (v z) (v z)/2) ≠ 0 := by
    unfold B
    rw [hr0]
    intro h
    apply hm.binary_discriminant x hx hp (H z) hHz
    linear_combination 4 * h
  have hU := product_coordinates (z := z)
    (p := fun t => eval (y t) (complexForm t.2))
    (h := fun w => eval (q w) (complexForm w)) rfl
    (bil_analytic hB hu hu) (bil_analytic hB hu hv) (bil_analytic hB hv hv) hdisc
  have heq (t : Plane (CPar b)) : y t - X t = t.1.1 • u t + t.1.2 • v t :=
    add_sub_cancel_left _ _
  have hex := hU (by
    filter_upwards [hs, hsys'] with t hst hxt
    have ht' := ht t
    have hg : gradP (complexForm t.2) (X t) = r t • X t := funext hxt.2
    rw [hg] at ht'
    have hd := sphere_remainder hxt.1 hst ht'
    rw [heq] at hd
    exact binary_eval hd)
  obtain ⟨U, hchart, hz, hfix, hprod⟩ := hex
  exact ⟨q, y, U, hq, AnalyticAt.pi hy, he, hy0,
    sphere_chart hq (AnalyticAt.pi hy) (hy0 _) hs hfree, hs, hchart, hz, hfix, hprod⟩

end BeyondBox.SphereRestriction
