module

public import BeyondBox.SphereRestriction.Partition
public import BeyondBox.SphereBands.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Restriction of torus Fourier sums to segments and smooth arclength arcs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

section

open Real SphereBands

variable {d : ℕ}

theorem control_of_one_band (hb : OneBand d) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (A : Finset (Fin d → ℤ)),
      2 ≤ R → (∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2) →
        BandControl A (C * R ^ ((d:ℝ)-3+ε)) := by
  obtain ⟨C, hc, h⟩ := hb ε he
  refine ⟨C, hc, ?_⟩
  intro R A hR hA H b w S hH hw hS hs
  exact (h R H b w S hR hH hw (fun n hn => ⟨hA n (hS hn), hs n hn⟩)).trans_eq (by ring)

private lemma sqrt_estimate {J C R E u : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hE : 0 ≤ E)
    (hj : J ≤ C * R ^ (u * 2) * E) : √J ≤ √C * R ^ u * √E := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hE, Real.sq_sqrt hC, ← Real.rpow_mul_natCast hR.le]
  simpa using hj

/-- The straight-segment assertion with no directional or basepoint dependence. -/
theorem segment_restriction (hb : OneBand d) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
      (p w : Fin d → ℝ), 2 ≤ R → (∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2) →
      (∑ j, (w j)^2 = 1) →
      √(∫ s in (0:ℝ)..1, ‖eigen A c (fun j => p j + s * w j)‖ ^ 2) ≤
        C * R ^ (((d:ℝ)-3)/2 + ε) * √(energy A c) := by
  obtain ⟨C, hc, h⟩ := control_of_one_band hb (ε := 2*ε) (by positivity)
  have hC : 0 < 2 * pathCost d 0 * C := by have := pathCost_pos d 0; positivity
  refine ⟨√(2 * pathCost d 0 * C), by positivity, ?_⟩
  intro R A c p w hR hA hw
  have hr : 0 < R := by linarith
  refine sqrt_estimate hC.le hr (energy_nonneg A c) ?_
  have hbR := h R A hR hA
  refine (segment_energy p w hw hr.le hA (by positivity) hbR c).trans_eq ?_
  rw [show (((d:ℝ)-3)/2 + ε) * 2 = (d:ℝ)-3 + 2*ε by ring]
  ring

/-- Uniform restriction for unit-speed curves in three dimensions with a fixed
length and coordinatewise Lipschitz bound on the velocity. -/
theorem curve_restriction (hb : OneBand 3) {ε T K : ℝ}
    (he : 0 < ε) (hT : 0 < T) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : UnitPath 3 T K) (R : ℝ)
      (A : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ),
      2 ≤ R → (∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2) →
      √(∫ s in (0:ℝ)..T, ‖eigen A c (γ.y s)‖ ^ 2) ≤
        C * R ^ ((1:ℝ)/4 + ε) * √(energy A c) := by
  obtain ⟨C, hc, h⟩ := control_of_one_band hb (ε := 2*ε) (by positivity)
  have hC : 0 < (2*T+1) * pathCost 3 K * C := by have := pathCost_pos 3 K; positivity
  refine ⟨√((2*T+1) * pathCost 3 K * C), by positivity, ?_⟩
  intro γ R A c hR hA
  have hr : 0 < R := by linarith
  refine sqrt_estimate hC.le hr (energy_nonneg A c) ?_
  have hbR : BandControl A (C * R ^ (2*ε)) := by simpa using h R A hR hA
  refine (γ.curve_energy hT hK (by linarith) hA (by positivity) hbR c).trans_eq ?_
  rw [show ((1:ℝ)/4 + ε) * 2 = 1/2 + 2*ε by ring, Real.rpow_add hr, Real.sqrt_eq_rpow]
  ring

end

section

open SphereBands

/-- A compact arclength arc with a `C²` lift has a common Lipschitz constant
for all velocity coordinates. No curvature lower bound is needed. -/
theorem unitPath_of_C2 {d : ℕ} (T : ℝ) (y : ℝ → Fin d → ℝ)
    (hy : ∀ j, ContDiff ℝ 2 (fun t => y t j))
    (hs : ∀ t ∈ Set.Icc (0:ℝ) T, ∑ j, (deriv (fun s => y s j) t)^2 = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ γ : UnitPath d T K, γ.y = y := by
  let u (j : Fin d) := deriv (fun t => y t j)
  let a (t : ℝ) (j : Fin d) := deriv (u j) t
  have hu (j : Fin d) : ContDiff ℝ 1 (u j) := (hy j).deriv'
  have ha : Continuous a := continuous_pi fun j => (hu j).continuous_deriv_one
  obtain ⟨K, hk⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    ha.continuousOn
  refine ⟨max K 0, le_max_right _ _, ⟨y, fun t j => u j t, fun j => (hy j).continuous,
    fun j => (hu j).continuous, ?_, hs, ?_⟩, rfl⟩
  · intro t _ j
    exact ((hy j).differentiable (by decide) t).hasDerivAt
  · intro t ht s hs' j
    have hb (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) T) : ‖deriv (u j) r‖ ≤ max K 0 :=
      (norm_le_pi_norm (a r) j).trans ((hk r hr).trans (le_max_left _ _))
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_deriv_le
        (f := u j) (fun r _ => (hu j).differentiable one_ne_zero r) hb hs' ht

/-- The smooth-curve assertion for compact arclength arcs specified by real lifts. -/
theorem smooth_restriction (hb : OneBand 3) {ε T : ℝ}
    (he : 0 < ε) (hT : 0 < T) (y : ℝ → Fin 3 → ℝ)
    (hy : ∀ j, ContDiff ℝ 2 (fun t => y t j))
    (hs : ∀ t ∈ Set.Icc (0:ℝ) T, ∑ j, (deriv (fun s => y s j) t)^2 = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (A : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ),
      2 ≤ R → (∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2) →
      Real.sqrt (∫ s in (0:ℝ)..T, ‖eigen A c (y s)‖ ^ 2) ≤
        C * R ^ ((1:ℝ)/4 + ε) * Real.sqrt (energy A c) := by
  obtain ⟨K, hK, γ, rfl⟩ := unitPath_of_C2 T y hy hs
  obtain ⟨C, hc, h⟩ := curve_restriction hb he hT hK
  exact ⟨C, hc, h γ⟩

end

section

open MeasureTheory UnitAddTorus SphereBands

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

/-- Finite Fourier expansion as a continuous function on the unit torus. -/
def toral (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    C(UnitAddTorus (Fin d), ℂ) := ∑ n ∈ A, c n • mFourier n

/-- Its ambient norm for Haar probability measure. -/
def haarNorm (u : C(UnitAddTorus (Fin d), ℂ)) : ℝ := ‖ContinuousMap.toLp 2 volume ℂ u‖

def wrap (y : Fin d → ℝ) : UnitAddTorus (Fin d) := fun j => (y j : UnitAddCircle)

lemma monomial_wrap (n : Fin d → ℤ) (y : Fin d → ℝ) :
    mFourier n (wrap y) = wave (pair y n) := by
  simp only [wave, pair, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
    mFourier, ContinuousMap.coe_mk, wrap, AddCircle.fourier_coe_apply]
  refine prod_congr rfl fun j _ => ?_
  congr 1
  push_cast
  ring

lemma toral_wrap (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (y : Fin d → ℝ) :
    toral A c (wrap y) = eigen A c y := by
  simp only [toral, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    monomial_wrap, eigen]

theorem haarNorm_sq (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    haarNorm (toral A c) ^ 2 = energy A c := by
  unfold haarNorm toral
  rw [map_sum]
  simp_rw [map_smul]
  exact orthonormal_mFourier.orthogonalFamily.norm_sum c A

lemma haarNorm_eq (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    haarNorm (toral A c) = Real.sqrt (energy A c) := by
  rw [← haarNorm_sq, Real.sqrt_sq (show 0 ≤ haarNorm (toral A c) from norm_nonneg _)]

/-- The straight arclength assertion on the torus with Haar probability norm. -/
theorem torus_segment (hb : OneBand d) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
      (p w : Fin d → ℝ), 2 ≤ R → (∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2) →
      (∑ j, (w j)^2 = 1) →
      Real.sqrt (∫ s in (0:ℝ)..1, ‖toral A c (wrap (fun j => p j + s * w j))‖ ^ 2) ≤
        C * R ^ (((d:ℝ)-3)/2 + ε) * haarNorm (toral A c) := by
  simp_rw [toral_wrap, haarNorm_eq]
  exact segment_restriction hb he

/-- The curved arclength assertion on the torus with Haar probability norm. -/
theorem torus_curve (hb : OneBand 3) {ε T : ℝ}
    (he : 0 < ε) (hT : 0 < T) (y : ℝ → Fin 3 → ℝ)
    (hy : ∀ j, ContDiff ℝ 2 (fun t => y t j))
    (hs : ∀ t ∈ Set.Icc (0:ℝ) T, ∑ j, (deriv (fun s => y s j) t)^2 = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (A : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ),
      2 ≤ R → (∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2) →
      Real.sqrt (∫ s in (0:ℝ)..T, ‖toral A c (wrap (y s))‖ ^ 2) ≤
        C * R ^ ((1:ℝ)/4 + ε) * haarNorm (toral A c) := by
  simp_rw [toral_wrap, haarNorm_eq]
  exact smooth_restriction hb he hT y hy hs

end

end BeyondBox.SphereRestriction
