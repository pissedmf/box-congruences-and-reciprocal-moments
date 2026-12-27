module

public import BeyondBox.SphereRestriction.Polynomial
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Morse openness and a uniform compact margin
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open MvPolynomial SphereBands Metric

variable {b : ℕ}

private lemma compact_sites : IsCompact {x : Point | ∑ j, x j ^ 2 = 1} := by
  apply (isCompact_closedBall (0 : Point) 1).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro x hx
    change ∑ j, x j ^ 2 = 1 at hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs]
    have h := single_le_sum (f := fun k => x k ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    nlinarith [sq_abs (x j)]

local instance : CompactSpace UnitSite := isCompact_iff_compactSpace.mp compact_sites

variable {X : Type*} [TopologicalSpace X]

private lemma gradient_cont {c : X → Coeff b} {x : X → Point}
    (hc : Continuous c) (hx : Continuous x) (j : Fin 3) :
    Continuous (fun z => gradient (c z) (x z) j) := by
  simp_rw [gradient_apply]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hc).mul ((MvPolynomial.continuous_eval _).comp hx)

private lemma hessian_cont {c : X → Coeff b} {x : X → Point}
    (hc : Continuous c) (hx : Continuous x) (j k : Fin 3) :
    Continuous (fun z => hessian (c z) (x z) j k) := by
  simp_rw [hessian_apply]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hc).mul ((MvPolynomial.continuous_eval _).comp hx)

private lemma dot_cont {x y : X → Point} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => dot (x z) (y z)) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hx).mul ((continuous_apply i).comp hy)

private lemma project_cont {x y : X → Point} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => project (x z) (y z)) :=
  continuous_pi fun i => ((continuous_apply i).comp hy).sub
    ((dot_cont hx hy).mul ((continuous_apply i).comp hx))

private lemma bad_closed (b : ℕ) :
    IsClosed {z : Coeff b × UnitSite × UnitSite |
      dot z.2.1 z.2.2 = 0 ∧ sphereGradient z.1 z.2.1 = 0 ∧
        sphereHessian z.1 z.2.1 z.2.2 = 0} := by
  have hc : Continuous (fun z : Coeff b × UnitSite × UnitSite => z.1) := continuous_fst
  have hx : Continuous (fun z : Coeff b × UnitSite × UnitSite => z.2.1.val) := by fun_prop
  have hu : Continuous (fun z : Coeff b × UnitSite × UnitSite => z.2.2.val) := by fun_prop
  have hg : Continuous (fun z : Coeff b × UnitSite × UnitSite => gradient z.1 z.2.1) :=
    continuous_pi (gradient_cont hc hx)
  have hh : Continuous (fun z : Coeff b × UnitSite × UnitSite =>
      sphereHessian z.1 z.2.1 z.2.2) := by
    apply project_cont hx
    exact continuous_pi fun i => (continuous_finsetSum _ fun j _ =>
      (hessian_cont hc hx i j).mul ((continuous_apply j).comp hu)).sub
      ((dot_cont hx hg).mul ((continuous_apply i).comp hu))
  exact IsClosed.inter (isClosed_eq (dot_cont hx hu) continuous_const)
    (IsClosed.inter (isClosed_eq (project_cont hx hg) continuous_const)
      (isClosed_eq hh continuous_const))

/-- The bad incidence set is closed and the point and normalized tangent
parameters live in compact spaces. -/
theorem isOpen_morse (b : ℕ) : IsOpen {c : Coeff b | Morse c} := by
  have h := isClosedMap_fst_of_compactSpace _ (bad_closed b)
  convert h.isOpen_compl using 1
  ext c
  constructor
  · intro hm
    rintro ⟨⟨c',x,u⟩, ⟨ht,hx,hu⟩, he⟩
    change c' = c at he
    subst c'
    exact hm x u ht hx hu
  · intro hbad x u ht hx hu
    exact hbad ⟨(c,x,u), ⟨ht,hx,hu⟩, rfl⟩

/-- Every compact Morse family admits a slightly enlarged compact family of
admissible approximants and a common nonzero coordinate bound. -/
theorem morse_margin {S : Set (Coeff b)} (hs : IsCompact S)
    (hm : ∀ c ∈ S, Morse c) :
    ∃ T : Set (Coeff b), IsCompact T ∧ (∀ c ∈ T, Morse c) ∧
      Margin (single S) (single T) := by
  obtain ⟨δ, hδ, hd⟩ := hs.exists_cthickening_subset_open (isOpen_morse b)
    (show S ⊆ {c | Morse c} from fun _ h => hm _ h)
  obtain ⟨r, hr, hc⟩ := hs.exists_isCompact_cthickening
  obtain ⟨B, hb⟩ := hs.isBounded.exists_norm_le
  let η := min δ r
  have hp : 0 < η := lt_min hδ hr
  have hd' : cthickening η S ⊆ {c | Morse c} :=
    (cthickening_mono (min_le_left δ r) S).trans hd
  refine ⟨cthickening η S, hc.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_right δ r) S), fun _ h => hd' h,
    η/2, max 1 B, by positivity, le_max_left _ _, ?_⟩
  intro c hc'
  change c 0 ∈ S at hc'
  constructor
  · intro j i
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (c 0) i).trans ((hb _ hc').trans (le_max_right _ _))
  · intro c' hclose
    have hdist : dist (c' 0) (c 0) ≤ η/2 := by
      rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using hclose 0 i
    refine ⟨mem_cthickening_of_dist_le _ _ _ _ hc' (hdist.trans (by linarith)), ?_⟩
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    by_contra! hlow
    have hsmall : dist 0 (c' 0) ≤ η/2 := by
      rw [dist_zero_left, pi_norm_le_iff_of_nonneg (by positivity)]
      exact fun i => by rw [Real.norm_eq_abs]; exact (hlow i).le
    have hzero : dist 0 (c 0) ≤ η :=
      (dist_triangle _ (c' 0) _).trans ((add_le_add hsmall hdist).trans_eq (add_halves _))
    exact zero_not_morse b (hd' (mem_cthickening_of_dist_le _ _ _ _ hc' hzero))

end BeyondBox.SphereRestriction
