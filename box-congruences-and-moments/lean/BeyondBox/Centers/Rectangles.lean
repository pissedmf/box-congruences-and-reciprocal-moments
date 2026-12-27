module

public import BeyondBox.Centers.Chunks

/-!
# Variation of rectangular exponential sums in both side lengths
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Centers

variable {α θ μ A B C L U V X Y W p s u y x t β δ ε κ K a b : ℝ}
variable {d h i j k m n q w N M R D T E : ℕ}

def phase (α : ℝ) (z : ℕ × ℕ) := α*((z.1:ℝ)*z.2)

def rectangle (α : ℝ) (h a b : ℕ) :=
  sumAt (segmentN a ×ˢ segmentN b) (phase α) h

def side (α : ℝ) (N h a : ℕ) :=
  ∑ i ∈ segmentN a, kernel N (α*h*i)

theorem rectangle_swap (α : ℝ) (h a b : ℕ) :
    rectangle α h a b = rectangle α h b a := by
  rw [rectangle,rectangle,sumAt,sumAt,sum_product,sum_product,sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp [phase,mul_comm (i:ℝ)]

theorem row (α : ℝ) (h i : ℕ) (hn : n ≤ N) :
    ‖∑ j ∈ segmentN n, e (h*phase α (i,j))‖ ≤ kernel N (α*h*i) := by
  refine le_trans (le_of_eq (congrArg norm ?_)) (translated (α*h*i) (α*h*i) hn)
  symm
  refine sum_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
  · simp only [mem_range,seg]
    omega
  · exact fun _ _ _ _ he => Nat.add_right_cancel he
  · intro j hj
    obtain ⟨h₁,h₂⟩ := seg.mp hj
    exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
  intro j _
  simp only [phase,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

theorem rectangle_le (α : ℝ) (h a : ℕ) (hn : n ≤ N) :
    ‖rectangle α h a n‖ ≤ side α N h a := by
  rw [rectangle,sumAt,sum_product]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => row α h i hn)

theorem side_major (α : ℝ) (h : ℕ) (hn : n ≤ N) :
    side α N h n ≤ major α N h :=
  (sum_le_sum_of_subset_of_nonneg (show segmentN n ⊆ segmentN N from
    Icc_subset_Icc le_rfl hn) fun _ _ _ => zero_le_one.trans (kernel_one ..)).trans
    (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem new_rows (α : ℝ) (h : ℕ) (hm : m ≤ M) (hn : n ≤ N) :
    ‖rectangle α h M n - rectangle α h m n‖ ≤ side α N h M - side α N h m := by
  have hs : segmentN m ⊆ segmentN M := Icc_subset_Icc le_rfl hm
  rw [rectangle,rectangle,sumAt,sumAt,sum_product,sum_product,← sum_sdiff_eq_sub hs,
    side,side,← sum_sdiff_eq_sub hs]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => row α h i hn)

theorem variation (α : ℝ) (h : ℕ) (hm : m ≤ M) (hn : n ≤ R) (hM : M ≤ N) (hR : R ≤ N) :
    ‖rectangle α h M R - rectangle α h m n‖ ≤
      (side α N h M + side α N h R) - (side α N h m + side α N h n) := by
  have hb := new_rows α h hn (hm.trans hM)
  rw [rectangle_swap α h R m,rectangle_swap α h n m] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ (rectangle α h m R) _).trans
    ((add_le_add (new_rows α h hm hR) hb).trans_eq (by ring))

end Centers

end BeyondBox.Pairs
