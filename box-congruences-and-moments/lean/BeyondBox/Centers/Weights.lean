module

public import BeyondBox.Centers.Tail

/-!
# Layer sums for the first and second moments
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

def rank (α : ℝ) (N h : ℕ) := (depth (α*h) N:ℝ)+1

theorem unlayer (α : ℝ) (N m : ℕ) (f : ℕ → ℝ) :
    ∑ h ∈ segmentN m, accum f (depth (α*h) N) =
    ∑ i ∈ segmentN N, ((large α m N i).card:ℝ)*f i := by
  have h (j : ℕ) : accum f (depth (α*j) N) =
      ∑ i ∈ segmentN N, if i ≤ depth (α*j) N then f i else 0 := by
    rw [← sum_filter,accum]
    congr 1
    ext i
    simp only [mem_filter,seg]
    have := depth_le (α*j) N
    omega
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← sum_filter,sum_const,nsmul_eq_mul,large]

theorem linear (α : ℝ) (N m : ℕ) :
    ∑ h ∈ segmentN m, rank α N h = (m:ℝ) + ∑ i ∈ segmentN N, ((large α m N i).card:ℝ) := by
  have hh := unlayer α N m (fun _ => 1)
  simp only [accum,sum_const,segment_card,nsmul_eq_mul,mul_one] at hh
  simp only [rank,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,segment_card,hh,add_comm]

theorem square (α : ℝ) (N m : ℕ) :
    ∑ h ∈ segmentN m, rank α N h^2 ≤ (m:ℝ) +
      ∑ i ∈ segmentN N, ((large α m N i).card:ℝ)*(3*i) := by
  let f (i : ℕ) := 3*(i:ℝ)
  have h (n : ℕ) : ((n:ℝ)+1)^2 ≤ 1 + accum f n := by
    induction n with
    | zero => simp [accum,segmentN]
    | succ n ih =>
      rw [accum_next]
      unfold f
      push_cast
      nlinarith
  have hh := sum_le_sum (s:=segmentN m) (fun j _ => h (depth (α*j) N))
  rw [sum_add_distrib,sum_const,segment_card,nsmul_eq_mul,mul_one,unlayer] at hh
  exact hh

theorem capped (hw : 0 < W) (N : ℕ) :
    ∑ i ∈ segmentN N, (if (i:ℝ) ≤ W then W else 0) ≤ W^2 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have ht : (segmentN N).filter (fun i : ℕ => (i:ℝ) ≤ W) ⊆ segmentN ⌊W⌋₊ := by
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact seg.mpr ⟨(seg.mp h).1,Nat.le_floor h'⟩
  have hh := card_le_card ht
  rw [segment_card] at hh
  rw [sq]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hh).trans (Nat.floor_le hw.le)) hw.le

theorem linear_tail (ha : Quality α θ A) (hm : 0 < m) (hN : 0 < N)
    (hl : Loss m N B) (hi : i ∈ segmentN N) :
    ((large α m N i).card:ℝ) ≤ 64*B*(m+cap θ A m N)*(1/i) := by
  have hp := ha.cap_pos hm hN
  have hu : (1:ℝ) ≤ i := by exact_mod_cast (seg.mp hi).1
  have hB := hl.one
  refine (tail ha hm hN (seg.mp hi).1 hl).trans ?_
  rw [mul_assoc (64*B),mul_one_div,add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_left
    (by positivity) (by linarith) (by nlinarith)) (by split <;> [exact le_rfl; positivity]))
    (by positivity)

theorem square_tail (ha : Quality α θ A) (hm : 0 < m) (hN : 0 < N)
    (hl : Loss m N B) (hi : i ∈ segmentN N) :
    ((large α m N i).card:ℝ)*(3*i) ≤ 192*B*((m:ℝ)*(1/i) +
      if (i:ℝ) ≤ cap θ A m N then cap θ A m N else 0) := by
  have h := (seg.mp hi).1
  refine (mul_le_mul_of_nonneg_right (tail ha hm hN h hl) (by positivity : 0 ≤ 3*(i:ℝ))).trans_eq ?_
  split <;> field_simp <;> ring

end Centers

end BeyondBox.Pairs
