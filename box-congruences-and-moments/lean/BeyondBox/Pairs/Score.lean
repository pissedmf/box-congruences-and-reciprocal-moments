module

public import BeyondBox.Pairs.Factors

/-!
# Supremum of the unnormalized sum over the divisors of an integer
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open BeyondBox.Pairs.Fourier

namespace Divisor

def value (H : ℝ → ℂ) (m : ℕ) (x : ℝ) := ∑ d ∈ m.divisors, H (x + log d)

def score (H : ℝ → ℂ) (m : ℕ) := ⨆ x, ‖value H m x‖

variable {F : ℝ → ℂ} (b : ℝ)

theorem le_score (hc : HasCompactSupport F) (hd : Continuous F) (m : ℕ) (x : ℝ) :
    ‖value (translate F b) m x‖ ≤ score (translate F b) m := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hd
  refine le_ciSup (f := fun y => ‖value (translate F b) m y‖) ?_ x
  refine ⟨m.divisors.card • (C+C),?_⟩
  rintro _ ⟨y,rfl⟩
  exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun i _ =>
    (norm_sub_le _ _).trans (add_le_add (hC _) (hC _)))

theorem score_nn (hc : HasCompactSupport F) (hd : Continuous F) (m : ℕ) :
    0 ≤ score (translate F b) m := (norm_nonneg _).trans (le_score b hc hd m 0)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Experiment ι} {w : R.Sample}

structure Indexes (R : Experiment ι) (w : R.Sample) (p : R.Slot → ℕ) : Prop extends ListOf p where
  angle : R.position w = fun i => log (p i) / 2

variable {p : R.Slot → ℕ} (h : Indexes R w p)
include h

theorem Indexes.exact (H : ℝ → ℂ) (x : ℝ) :
    value H (item p univ) x =
      (2:ℂ)^Fintype.card R.Slot * R.toss w (x + log (item p univ) / 2) H := by
  rw [value,h.toListOf.sum,toss_eq]
  refine sum_congr rfl fun s _ => ?_
  rw [h.angle,h.toListOf.signed]
  congr 1
  ring
where
  toss_eq (y : ℝ) : (2:ℂ)^Fintype.card R.Slot * R.toss w y H =
      ∑ s : Finset R.Slot, H (y + phase (R.position w) s) := by
    rw [Experiment.toss,mul_inv_cancel_left₀ (by positivity)]

theorem Indexes.bound (hc : HasCompactSupport F) (hd : Continuous F) :
    score (translate F b) (item p univ) ≤
      (2:ℝ)^Fintype.card R.Slot * R.Z (translate F b) w := by
  apply ciSup_le
  intro x
  rw [h.exact,norm_mul,norm_pow,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (R.le_Z b hc hd _ _) (by positivity)

end Divisor

end BeyondBox.Pairs
