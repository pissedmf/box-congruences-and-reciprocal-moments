module

public import BeyondBox.SphereRestriction.Coordinates
public import BeyondBox.SphereRestriction.Kernel
public import BeyondBox.SphereRestriction.ComplexForm
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Regular site coordinates on the complex quadric
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open MvPolynomial
open scoped Topology

variable {b : ℕ}

private lemma regular_minor {c : Coeff b} (x : UnitSite) (hx : sphereGradient c x ≠ 0) :
    ∃ i j, x.val i * gradient c x j - x.val j * gradient c x i ≠ 0 := by
  by_contra! h
  apply hx
  funext j
  change gradient c x j - dot x (gradient c x) * x.val j = 0
  have hg : gradient c x j = dot x x * gradient c x j := by rw [dot_unit, one_mul]
  apply sub_eq_zero.mpr
  refine hg.trans ?_
  simp only [dot, sum_mul]
  exact sum_congr rfl fun i _ => by linear_combination x.val i * h i j

abbrev RegularSpace (b : ℕ) := CPt × CPar b

/-- Two ambient coordinates are replaced by the measurement and the sphere
equation, leaving one complementary coordinate and the coefficients fixed. -/
def regularMap (b : ℕ) (i j : Fin 3) (z : RegularSpace b) : RegularSpace b :=
  (fun k => if k = i then eval z.1 (complexForm z.2) else
    if k = j then (∑ l, z.1 l ^ 2) - 1 else z.1 k, z.2)

lemma analytic_regular (z : RegularSpace b) (i j : Fin 3) :
    AnalyticAt ℂ (regularMap b i j) z := by
  have hX (k : Fin 3) : AnalyticAt ℂ (fun v : RegularSpace b => v.1 k) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).analyticAt _).comp
      ((ContinuousLinearMap.fst ℂ CPt (CPar b)).analyticAt z)
  have hW (k : Fin (coeffDim b)) : AnalyticAt ℂ (fun v : RegularSpace b => v.2 k) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (coeffDim b) => ℂ) k).analyticAt _).comp
      ((ContinuousLinearMap.snd ℂ CPt (CPar b)).analyticAt z)
  have h (k : Fin 3) : AnalyticAt ℂ (fun v => (regularMap b i j v).1 k) z := by
    simp only [regularMap]
    split_ifs
    · simp only [complexForm, map_sum, map_mul, eval_C]
      exact Finset.analyticAt_fun_sum _ fun l _ =>
        (hW l).mul (analytic_eval (y := fun v : RegularSpace b => v.1) hX _)
    · fun_prop
    · exact hX k
  exact (AnalyticAt.pi h).prod analyticAt_snd

private lemma regular_kernel {i j : Fin 3} (c : Coeff b) (x : UnitSite)
    (hne : x.val i * gradient c x j - x.val j * gradient c x i ≠ 0) (u : CPt)
    (hs : ∑ k, (x.val k : ℂ) * u k = 0)
    (hp : ∑ k, (gradient c x k : ℂ) * u k = 0)
    (hr : ∀ k, k ≠ i → k ≠ j → u k = 0) : u = 0 := by
  have hij : i ≠ j := by rintro rfl; simp at hne
  have h (a : Point) : ∑ k, (a k : ℂ) * u k = (a i : ℂ) * u i + (a j : ℂ) * u j := by
    rw [← sum_subset (subset_univ ({i,j} : Finset (Fin 3))) (by
      intro k _ hk
      simp only [mem_insert, mem_singleton, not_or] at hk
      rw [hr k hk.1 hk.2, mul_zero])]
    simp [hij]
  rw [h] at hp hs
  have hn : (x.val i : ℂ) * gradient c x j - (x.val j : ℂ) * gradient c x i ≠ 0 := by
    exact_mod_cast hne
  funext k
  change u k = 0
  by_cases hi : k = i
  · subst k
    apply mul_left_cancel₀ hn
    linear_combination (gradient c x j : ℂ) * hs - (x.val j : ℂ) * hp
  by_cases hj : k = j
  · subst k
    apply mul_left_cancel₀ hn
    linear_combination (x.val i : ℂ) * hp - (gradient c x i : ℂ) * hs
  exact hr k hi hj

def RegularChart (c : Coeff b) (x : UnitSite) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ LocalChart (regularMap b i j) (liftReal x.val, liftReal c)

/-- At every regular site the measurement itself may be used as one of the
holomorphic site coordinates. -/
theorem regular_chart {c : Coeff b} (x : UnitSite) (hx : sphereGradient c x ≠ 0) :
    RegularChart c x := by
  obtain ⟨i,j,hne⟩ := regular_minor x hx
  have hij : i ≠ j := by rintro rfl; simp at hne
  let z : RegularSpace b := (liftReal x.val, liftReal c)
  refine ⟨i, j, hij, chart_of_injective (analytic_regular z i j) ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,w⟩ hw
  have h := (analytic_regular z i j).differentiableAt.hasFDerivAt.hasLineDerivAt (u,w)
  rw [hw] at h
  change HasDerivAt (fun t : ℂ => regularMap b i j (z + t • (u,w))) 0 0 at h
  have hz : w = 0 := by
    have hw' : HasDerivAt (fun t : ℂ => liftReal c + t • w) 0 0 :=
      (ContinuousLinearMap.snd ℂ CPt (CPar b)).hasFDerivAt.comp_hasDerivAt 0 h
    have hd := ((hasDerivAt_id' (0:ℂ)).smul_const w).const_add (liftReal c)
    simpa using hd.unique hw'
  subst w
  let y (t : ℂ) := liftReal x.val + t • u
  have hy (k : Fin 3) : HasDerivAt (fun t => y t k) (u k) 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℂ)).mul_const (u k)).const_add
      (liftReal x.val k)
  have hy0 : y 0 = liftReal x.val := by simp [y]
  have hd : HasDerivAt (fun t : ℂ => (regularMap b i j (y t,liftReal c)).1) 0 0 := by
    have hd := (ContinuousLinearMap.fst ℂ CPt (CPar b)).hasFDerivAt.comp_hasDerivAt 0 h
    simpa only [z, Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero] using! hd
  have hu : u = 0 := by
    apply regular_kernel c x hne
    · have hq : HasDerivAt (fun t => (∑ k, y t k ^ 2) - 1) 0 0 := by
        simpa [regularMap, hij.symm] using hasDerivAt_pi.mp hd j
      have ht := HasDerivAt.fun_sum (u := univ) (A := fun k t => y t k ^ 2)
        (A' := fun k => 2 * y 0 k * u k) (fun k _ => by simpa using! (hy k).pow 2)
      have he := (ht.sub_const 1).unique hq
      rw [hy0] at he
      have he' : (2:ℂ) * (∑ k, (x.val k : ℂ) * u k) = 0 := by
        simpa only [Finset.mul_sum, liftReal, mul_assoc] using he
      exact (mul_eq_zero.mp he').resolve_left two_ne_zero
    · have hp : HasDerivAt (fun t => eval (y t) (complexForm (liftReal c))) 0 0 := by
        simpa [regularMap] using hasDerivAt_pi.mp hd i
      have he := (eval_deriv (x := y) hy (complexForm (liftReal c))).unique hp
      rw [hy0] at he
      simpa only [gradient, complexForm_real, pderiv_map, complex_eval] using he
    · intro k hi hj
      exact (hy k).unique (by simpa [regularMap, hi, hj] using hasDerivAt_pi.mp hd k)
  rw [hu]
  rfl

end BeyondBox.SphereRestriction
