module

public import BeyondBox.Pairs.Discrete

/-!
# Binary choices on occurrence indices, including repeated primes
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Octet

namespace Experiment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Experiment ι)

abbrev Slot := (j : ι) × Fin (R.count j)

def position (w : R.Sample) (i : R.Slot) := (R.bins i.1).angle (w i.1 i.2)

def rescale (P : ℝ) : Experiment ι where
  α := R.α
  count := R.count
  bins j := ⟨(R.bins j).law, fun a => (R.bins j).angle a / P⟩

def toss (w : R.Sample) (x : ℝ) (H : ℝ → ℂ) :=
  ((2:ℂ)^Fintype.card R.Slot)⁻¹ *
    ∑ s : Finset R.Slot, H (x + phase (R.position w) s)

omit [DecidableEq ι] in
theorem product (w : R.Sample) (P : ℝ) (k : ℤ) :
    (R.rescale P).phi w k = ∏ i, cos (R.position w i * (k/P)) := by
  rw [Fintype.prod_sigma]
  simp only [phi,rescale,position,← mul_div_assoc]
  exact prod_congr rfl fun j _ => prod_congr rfl fun i _ => by rw [mul_comm]

theorem atom (w : R.Sample) (P x : ℝ) (k : ℤ) :
    (∑ s : Finset R.Slot, wave (k*((x + phase (R.position w) s)/P))) =
      wave (k*(x/P)) * ((2:ℂ)^Fintype.card R.Slot * ((R.rescale P).phi w k:ℂ)) := by
  rw [R.product,← sign_identity,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [← wave_add]; congr 1; ring

theorem toss_poly (w : R.Sample) (P x : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) :
    R.toss w x (fun y => poly s a (y/P)) =
      poly s ((R.rescale P).filterCoeff a w) (x/P) := by
  unfold toss poly
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum,R.atom]
  simp only [filterCoeff]
  have : (2:ℂ)^Fintype.card R.Slot ≠ 0 := by positivity
  field_simp

theorem toss_bound (w : R.Sample) (x : ℝ) {H G : ℝ → ℂ} {δ : ℝ}
    (he : ∀ s, ‖H (x + phase (R.position w) s) - G (x + phase (R.position w) s)‖ ≤ δ) :
    ‖R.toss w x H‖ ≤ ‖R.toss w x G‖ + δ := by
  refine (norm_le_norm_add_norm_sub' _ (R.toss w x G)).trans ?_
  refine add_le_add le_rfl ?_
  rw [toss,toss,← mul_sub,← sum_sub_distrib,norm_mul,norm_inv]
  have hh : ‖(2:ℂ)^Fintype.card R.Slot‖ = (2:ℝ)^Fintype.card R.Slot := by simp
  rw [hh,inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  have hb := sum_le_card_nsmul univ _ _ (fun i _ => he i)
  simpa only [card_univ,Fintype.card_finset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using hb

end Experiment

end BeyondBox.Pairs
