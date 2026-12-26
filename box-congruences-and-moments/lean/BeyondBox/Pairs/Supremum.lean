module

public import BeyondBox.Pairs.Translate

/-!
# The random divisor smoothing estimate, uniform in the entire list of translations
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open scoped ContDiff
open BeyondBox.Pairs.Fourier

theorem Law.adaptive {α : Type*} [Fintype α] (L : Law α) (g : α → ℝ → ℝ) {K : ℝ}
    (h : ∀ x : α → ℝ, L.avg (fun i => g i (x i)) ≤ K) :
    L.avg (fun i => ⨆ x, g i x) ≤ K := by
  apply le_of_forall_pos_le_add
  intro ε he
  have ht (i) : ∃ x, (⨆ y, g i y) - ε < g i x :=
    exists_lt_of_lt_ciSup (sub_lt_self _ he)
  choose x hx using ht
  refine le_trans (b := L.avg (fun i => g i (x i) + ε)) ?_ ?_
  · exact L.mono fun i => by linarith [hx i]
  rw [Law.add,Law.constant]
  exact add_le_add (h x) le_rfl

namespace Experiment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Experiment ι) {F : ℝ → ℂ}

def Z (H : ℝ → ℂ) (w : R.Sample) := ⨆ x, ‖R.toss w x H‖

theorem le_Z (b : ℝ) (hc : HasCompactSupport F) (hd : Continuous F)
    (w : R.Sample) (x : ℝ) : ‖R.toss w x (translate F b)‖ ≤ R.Z (translate F b) w := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hd
  refine le_ciSup (f := fun y => ‖R.toss w y (translate F b)‖) ?_ x
  refine ⟨C+C,?_⟩
  rintro _ ⟨y,rfl⟩
  have he : ∀ t, ‖translate F b t - (0:ℂ)‖ ≤ C+C := fun t => by
    rw [sub_zero]
    exact (norm_sub_le _ _).trans (add_le_add (hC _) (hC _))
  have h := R.toss_bound w y (G := fun _ => 0) (H := translate F b)
    (fun _ => he _)
  simpa only [toss,sum_const_zero,mul_zero,norm_zero,zero_add] using h

theorem nonneg (b : ℝ) (hc : HasCompactSupport F) (hd : Continuous F) (w : R.Sample) :
    0 ≤ R.Z (translate F b) w := (norm_nonneg _).trans (R.le_Z b hc hd w 0)

/-- The only arithmetic requirement is the one-prime estimate in Admissible.
The constant does not depend on the bins, their counts or the sampling laws. -/
theorem smoothing (b : ℝ) (hc : HasCompactSupport F) (hd : ContDiff ℝ ∞ F) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℝ), 2 < exp q → ∀ R : Experiment BoxIndex, R.Admissible q →
      R.law.avg (R.Z (translate F b)) ≤ K * exp (-10080*q) := by
  obtain ⟨D,C,T⟩ := exists_transform b hc hd
  have hp := T.pos
  refine ⟨sumConstant (5*C) + 5*C,add_pos_of_nonneg_of_pos
    (constant_nn (by positivity)) (by positivity),?_⟩
  intro q hq R hR
  exact R.law.adaptive (fun w x => ‖R.toss w x (translate F b)‖)
    (R.sample hR (by positivity) (T.packet hq))

end Experiment

end BeyondBox.Pairs
