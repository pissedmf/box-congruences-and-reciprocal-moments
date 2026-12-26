module

public import BeyondBox.Energy.Hardy

/-!
# The reduced-frequency kernel on a finite square
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {T R N d e f w v b i j k Z : ℕ}

theorem hardy (a : ℕ → ℝ) (hn : ∀ i, 0 ≤ a i) (N : ℕ) :
    ∑ i ∈ segmentN N, ∑ j ∈ segmentN N, a i*a j/(max i j : ℕ) ≤
      4*∑ i ∈ segmentN N, (a i)^2 := by
  let h (i j : ℕ) := if j ≤ i then a i*a j/i else 0
  trans ∑ i ∈ segmentN N, ∑ j ∈ segmentN N, (h i j + h j i)
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hn' (k l : ℕ) : 0 ≤ h k l := by
      unfold h
      split
      · exact div_nonneg (mul_nonneg (hn _) (hn _)) (by positivity)
      exact le_rfl
    rcases le_total j i with hj | hi
    · refine le_trans ?_ (le_add_of_nonneg_right (hn' j i))
      unfold h
      rw [ite_eq_left hj,max_eq_left hj]
    refine le_trans ?_ (le_add_of_nonneg_left (hn' i j))
    unfold h
    rw [ite_eq_left hi,max_eq_right hi,mul_comm]
  simp_rw [sum_add_distrib]
  rw [sum_comm (f:=fun i j => h j i)]
  have ht : ∑ i ∈ segmentN N, ∑ j ∈ segmentN N, h i j ≤
      2*∑ i ∈ segmentN N, (a i)^2 := triangular a N
  linarith

def atom (w v : ℕ) : ℝ := if w = v then 1 else 0

theorem atom_nn (w v : ℕ) : 0 ≤ atom w v := by unfold atom; split <;> simp

def rep (N w : ℕ) := ∑ i ∈ index N, atom (gap i) w

theorem rep_nn (N w : ℕ) : 0 ≤ rep N w := sum_nonneg fun _ _ => atom_nn ..

theorem diagonal_paid (hw : 0 < w) (M R v : ℕ) :
    ∑ d ∈ segmentN M, ∑ e ∈ segmentN R, atom w (d*e) * atom v (d*e) ≤ weight R w v := by
  rw [sum_comm]
  by_cases he : w = v
  · subst v
    rw [weight,ite_eq_left rfl,small]
    have eq (e : ℕ) (he : e ∈ segmentN R) :
        ∑ d ∈ segmentN M, atom w (d*e)*atom w (d*e) ≤
          if e ∣ w then (1:ℝ) else 0 := by
      have hp := (seg.mp he).1
      have heq (j : ℕ) : atom w j * atom w j = (if w = j then (1:ℝ) else 0) := by
        unfold atom
        split <;> simp
      simp only [heq,sum_boole]
      split
      · norm_cast
        exact card_le_one.mpr fun i hi j hj => Nat.eq_of_mul_eq_mul_right hp
          (((mem_filter.mp hi).2).symm.trans (mem_filter.mp hj).2)
      next h =>
        have hz : (segmentN M).filter (fun d => w = d*e) = ∅ :=
          filter_eq_empty_iff.mpr fun i _ hi => h (by rw [hi]; exact dvd_mul_left _ _)
        simp [hz]
    refine (sum_le_sum eq).trans ?_
    rw [sum_boole]
    exact Nat.cast_le.mpr (card_le_card fun e he =>
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2,hw.ne'⟩,
        (seg.mp (mem_filter.mp he).1).2⟩)
  rw [weight,ite_eq_right he]
  exact le_of_eq (sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
    unfold atom
    split <;> split <;> simp_all)

end Variance

end BeyondBox.Pairs
