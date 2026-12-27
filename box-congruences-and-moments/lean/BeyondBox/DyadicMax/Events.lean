module

public import BeyondBox.DyadicMax.Grid

/-!
# Chebyshev and almost sure bounds for finite families of grids
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Pairs.Variance Filter MeasureTheory

theorem law_probability : IsProbabilityMeasure law := by
  constructor
  simp [law]

attribute [local instance] law_probability

/-- Failure somewhere on the grid, at an absolute discrepancy threshold. -/
def bad (D : ℕ → ℕ → ℝ → ℝ) (a b : ℕ) (u : ℝ) : Set ℝ :=
  {y | ∃ n ≤ 2^a, ∃ p ≤ 2^b, u < |D n p y|}

variable {D : ℕ → ℕ → ℝ → ℝ} {a b : ℕ} {u : ℝ}

theorem bad_measure (hD : ∀ n p, Good (D n p)) (hu : 0 < u) (a b : ℕ) :
    law.real (bad D a b u) ≤ avg (gridMax a b D) / u^2 := by
  have hs : bad D a b u ⊆ {y | u^2 ≤ gridMax a b D y} := by
    rintro y ⟨n,hn,p,hp,h⟩
    have hs' : u^2 < (D n p y)^2 := sq_lt_sq.mpr (by rwa [abs_of_pos hu])
    exact hs'.le.trans (le_gridMax hn hp)
  have hge : 0 ≤ᵐ[law] gridMax a b D :=
    Eventually.of_forall fun y => (sq_nonneg (D 0 0 y)).trans
      (le_gridMax (Nat.zero_le _) (Nat.zero_le _))
  apply (measureReal_mono hs (measure_ne_top law _)).trans
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg hge (good_gridMax hD a b).int _

theorem bad_measure_relative {V C : ℝ} (hD : ∀ n p, Good (D n p))
    (hu : 0 < u) (hV : 0 < V) (hC : avg (gridMax a b D) / V^2 ≤ C) :
    law.real (bad D a b (u * V)) ≤ C / u^2 := by
  apply (bad_measure hD (mul_pos hu hV) a b).trans
  rw [mul_pow, mul_comm (u^2), div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right hC (sq_nonneg _)

variable {ι : Type*}

/-- A simultaneous tail bound, permitting different normalizations for each direction
and each upper endpoint of the interval-length band. -/
theorem joint_tail (s : Finset ι) (D : ι → ℕ → ℕ → ℝ → ℝ) (a b : ℕ)
    (V C : ι → ℝ) (hD : ∀ z ∈ s, ∀ n p, Good (D z n p)) (hu : 0 < u)
    (hV : ∀ z ∈ s, 0 < V z) (hC : ∀ z ∈ s, avg (gridMax a b (D z)) / (V z)^2 ≤ C z) :
    law.real {y | ∃ z ∈ s, ∃ n ≤ 2^a, ∃ p ≤ 2^b, u * V z < |D z n p y|} ≤
      (∑ z ∈ s, C z) / u^2 := by
  have hs : {y | ∃ z ∈ s, ∃ n ≤ 2^a, ∃ p ≤ 2^b, u * V z < |D z n p y|} ⊆
      ⋃ z ∈ s, bad (D z) a b (u * V z) := by
    rintro y ⟨z,hz,h⟩
    exact Set.mem_iUnion₂.mpr ⟨z,hz,h⟩
  apply (measureReal_mono hs (measure_ne_top law _)).trans
  apply (measureReal_biUnion_finset_le s (fun z => bad (D z) a b (u * V z))).trans
  rw [Finset.sum_div]
  exact sum_le_sum fun z hz => bad_measure_relative (hD z hz) hu (hV z hz) (hC z hz)

/-- Borel--Cantelli with a real summable upper bound that need only hold eventually. -/
theorem ae_eventually_avoid {A : ℕ → Set ℝ} {P : ℕ → ℝ} (hP : Summable P)
    (hA : ∀ᶠ m in atTop, law.real (A m) ≤ P m) :
    ∀ᵐ y ∂law, ∀ᶠ m in atTop, y ∉ A m := by
  have hsum : Summable (fun m => law.real (A m)) := by
    have hmin : Summable (fun m => min (law.real (A m)) |P m|) :=
      Summable.of_nonneg_of_le (fun m => le_min measureReal_nonneg (abs_nonneg _))
        (fun m => min_le_right _ _) hP.abs
    apply hmin.congr_atTop
    filter_upwards [hA] with m hm using min_eq_left (hm.trans (le_abs_self _))
  apply ae_eventually_notMem
  have hts := ENNReal.ofReal_tsum_of_nonneg (f := fun m => law.real (A m))
    (fun _ => measureReal_nonneg) hsum
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top law _)] at hts
  exact hts ▸ ENNReal.ofReal_ne_top

/-- Almost surely all tests on all sufficiently late grids hold simultaneously. -/
theorem ae_grid_bound {s : ℕ → Finset ι} {D : ℕ → ι → ℕ → ℕ → ℝ → ℝ}
    {a b : ℕ → ℕ} {V : ℕ → ι → ℝ} {u P : ℕ → ℝ}
    (hP : Summable P)
    (hbad : ∀ᶠ m in atTop, law.real {y | ∃ z ∈ s m, ∃ n ≤ 2^(a m), ∃ p ≤ 2^(b m),
      u m * V m z < |D m z n p y|} ≤ P m) :
    ∀ᵐ y ∂law, ∀ᶠ m in atTop, ∀ z ∈ s m, ∀ n ≤ 2^(a m), ∀ p ≤ 2^(b m),
      |D m z n p y| ≤ u m * V m z := by
  filter_upwards [ae_eventually_avoid hP hbad] with y hy
  filter_upwards [hy] with m hm
  intro z hz n hn p hp
  exact le_of_not_gt fun h => hm ⟨z,hz,n,hn,p,hp,h⟩

end BeyondBox.DyadicMax
