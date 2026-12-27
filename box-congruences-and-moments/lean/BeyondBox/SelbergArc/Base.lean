module

public import BeyondBox.Variance.Counts

/-!
# Counts for moving half-open intervals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SelbergArc

open Pairs Pairs.Size Pairs.Variance MeasureTheory

variable {ι : Type*}

/-- The count with multiplicity in the arc `y + [u,u+p)` modulo one. -/
def count (s : Finset ι) (ξ : ι → ℝ) (y u p : ℝ) : ℝ :=
  ∑ i ∈ s, if ∃ z : ℤ, ξ i - y - z ∈ Set.Ico u (u+p) then (1 : ℝ) else 0

theorem count_eq_hits (s : Finset ι) (ξ : ι → ℝ) (y u p : ℝ) :
    count s ξ y u p = ∑ i ∈ s, hit u p 1 (ξ i - y) := by
  simp only [count, hit, Arc.inside, Nat.cast_one, mul_one]

theorem good_translate (a u p : ℝ) : Good (fun y => hit u p 1 (a - y)) := by
  obtain ⟨h, c, hc⟩ := good_hit u p 1
  exact ⟨h.comp (measurable_const.sub measurable_id), c, fun y => hc (a-y)⟩

theorem count_good (s : Finset ι) (ξ : ι → ℝ) (u p : ℝ) :
    Good (fun y => count s ξ y u p) := by
  simp_rw [count_eq_hits]
  exact good_sum (F := fun i y => hit u p 1 (ξ i - y)) (fun i _ => good_translate _ _ _)

theorem count_sq_integrable (s : Finset ι) (ξ : ι → ℝ) (u p : ℝ) :
    IntegrableOn (fun y => (count s ξ y u p - s.card*p)^2) (Set.Ico (0 : ℝ) 1) :=
  ((count_good s ξ u p).sub (good_const _)).sq.int

theorem count_avg (s : Finset ι) (ξ : ι → ℝ) (u : ℝ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    avg (fun y => count s ξ y u p) = s.card*p := by
  simp_rw [count_eq_hits]
  rw [avg_sum (F := fun i y => hit u p 1 (ξ i - y)) (fun i _ => good_translate _ _ _)]
  trans ∑ _i ∈ s, p
  · refine sum_congr rfl fun i _ => ?_
    have h := avg_one hp hp1 u
    rw [avg_interval, intervalIntegral.integral_comp_sub_left, sub_zero]
    rw [avg_interval] at h
    exact (show (∫ x in ξ i - 1..ξ i, hit u p 1 x) = ∫ x in (0:ℝ)..1, hit u p 1 x by
      simpa using (periodic u p 1).intervalIntegral_add_eq (ξ i - 1) 0).trans h
  rw [sum_const, nsmul_eq_mul]

end BeyondBox.SelbergArc
