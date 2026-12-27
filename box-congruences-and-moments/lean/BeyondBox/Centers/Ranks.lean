module

public import BeyondBox.Centers.Weights

/-!
# Two uniform moments for the largest short direction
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

theorem rank_sum (ha : Quality α θ A) (hm : 0 < m) (hN : 0 < N)
    (hl : Loss m N B) (hb : H N ≤ B) :
    ∑ h ∈ segmentN m, rank α N h ≤ 65*B^2*(m+cap θ A m N) := by
  have hw := ha.cap_pos hm hN
  have ho := hl.one
  rw [linear]
  have ht := sum_le_sum (s:=segmentN N) (fun _ hi => linear_tail ha hm hN hl hi)
  rw [← mul_sum,← H] at ht
  have hu : (m:ℝ) ≤ B^2*(m+cap θ A m N) :=
    (le_add_of_nonneg_right hw.le).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ho))
  have hi := mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 64*B*(m+cap θ A m N))
  linarith

theorem rank_squares (ha : Quality α θ A) (hm : 0 < m) (hN : 0 < N)
    (hl : Loss m N B) (hb : H N ≤ B) :
    ∑ h ∈ segmentN m, rank α N h^2 ≤ 193*B^2*(m+cap θ A m N^2) := by
  have hw := ha.cap_pos hm hN
  have ho := hl.one
  refine (square α N m).trans ?_
  have ht := sum_le_sum (s:=segmentN N) (fun _ hi => square_tail ha hm hN hl hi)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← H] at ht
  have hu : (m:ℝ) ≤ B^2*(m+cap θ A m N^2) :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ho))
  have he := (capped hw N).trans (le_mul_of_one_le_right (sq_nonneg _) ho)
  have hi := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) m)) he)
    (by positivity : 0 ≤ 192*B)
  linarith

def kernel (N : ℕ) (x : ℝ) := 1 + ∑ i ∈ segmentN N, near i x

theorem kernel_one (N : ℕ) (x : ℝ) : 1 ≤ kernel N x :=
  le_add_of_nonneg_right (sum_nonneg fun i _ => by unfold near; split <;> norm_num)

def major (α : ℝ) (N h : ℕ) := (N:ℝ) + ∑ u ∈ segmentN N, kernel N (α*h*u)

theorem major_ge (α : ℝ) (N h : ℕ) : (N:ℝ) ≤ major α N h :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => zero_le_one.trans (kernel_one ..))

theorem major_at (hb : H N ≤ B) (ho : 1 ≤ B) (α : ℝ) (h : ℕ) :
    major α N h ≤ 11*B*N*rank α N h := by
  have he := sum_le_sum (s:=segmentN N) fun i hi => layer (α*h) hi
  simp_rw [div_eq_mul_one_div (9*_ * (N:ℝ))] at he
  rw [← mul_sum,← H] at he
  rw [major]
  simp only [kernel,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,segment_card]
  rw [sum_comm]
  have hv : 1 ≤ rank α N h := by simp [rank]
  have hv' := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le ho hv)
    (Nat.cast_nonneg (α:=ℝ) N)
  have hh := mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 9*rank α N h*N)
  unfold rank at *
  linarith

end Centers

end BeyondBox.Pairs
