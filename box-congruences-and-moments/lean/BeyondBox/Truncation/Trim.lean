module

public import BeyondBox.Energy.Large

/-!
# Removing hits with a large common divisor
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {M T R N d e f w v b i j k Z : ℕ} {u p x δ L : ℝ} {a b' : ℤ}

def kept (R w : ℕ) (u p x : ℝ) :=
  ∃ k : ℤ, x*w-k ∈ Set.Ico u (u+p) ∧ w.gcd k.natAbs ≤ R

def trim (R w : ℕ) (u p x : ℝ) : ℝ := if kept R w u p x then 1 else 0

theorem trim_good (R w : ℕ) (u p : ℝ) : Good (trim R w u p) := by
  refine ⟨Measurable.ite ?_ measurable_const measurable_const,1,fun x => ?_⟩
  · unfold kept
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun z => ?_
    by_cases h : w.gcd z.natAbs ≤ R
    · simp only [h,and_true]
      exact measurableSet_Ico.preimage ((measurable_id.mul_const (w : ℝ)).sub_const (z : ℝ))
    simp [h]
  unfold trim
  split <;> simp

theorem trim_nn (R w : ℕ) (u p x : ℝ) : 0 ≤ trim R w u p x := by
  unfold trim
  split <;> simp

theorem hit_nn (u p : ℝ) (w : ℕ) (x : ℝ) : 0 ≤ hit u p w x := by
  unfold hit
  split <;> simp

theorem trim_le (R w : ℕ) (u p x : ℝ) : trim R w u p x ≤ hit u p w x := by
  unfold trim
  split
  next h =>
    obtain ⟨z,hz,_⟩ := h
    rw [hit,ite_eq_left (show inside x u p w from ⟨z,hz⟩)]
  exact hit_nn ..

theorem discarded (hw : 0 < w) (h : inside x u p w) (ht : ¬kept R w u p x) :
    ∃ d ∈ w.divisors, R < d ∧ inside x (u/d) (p/d) (w/d) := by
  obtain ⟨k,hk⟩ := h
  let d := w.gcd k.natAbs
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hw
  have hw' : d ∣ w := Nat.gcd_dvd_left _ _
  have hr : R < d := lt_of_not_ge fun he => ht ⟨k,hk,he⟩
  obtain ⟨j,hj⟩ := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right w k.natAbs)
  refine ⟨d,Nat.mem_divisors.mpr ⟨hw',hw.ne'⟩,hr,j,?_⟩
  have hp : 0 < (d:ℝ) := by positivity
  have hm : (d:ℝ)*((w/d:ℕ):ℝ) = w := by exact_mod_cast Nat.mul_div_cancel' hw'
  rw [hj,Int.cast_mul,Int.cast_natCast] at hk
  rw [Set.mem_Ico,← add_div,div_le_iff₀ hp,lt_div_iff₀ hp]
  rw [show (x*((w/d:ℕ):ℝ)-j)*d=x*w-(w.gcd k.natAbs:ℝ)*j by
    change _ = x*w-(d:ℝ)*j
    linear_combination x*hm]
  exact hk

end Variance

end BeyondBox.Pairs
