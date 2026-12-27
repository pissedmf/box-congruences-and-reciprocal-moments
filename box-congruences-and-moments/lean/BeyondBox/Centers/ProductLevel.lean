module

public import BeyondBox.Centers.Rectangles

/-!
# Summing the variation of product-list blocks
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

def boxes (A C : ℝ) (k : ℕ) := Limit.rect (fun _ => True) k A C

theorem boxes_eq (A C : ℝ) (k : ℕ) :
    boxes A C k = segmentN ⌊A*k⌋₊ ×ˢ segmentN ⌊C*k⌋₊ := by
  simp [boxes,Limit.rect]

theorem width_mono (hA : 0 ≤ A) (h : m ≤ n) : ⌊A*m⌋₊ ≤ ⌊A*n⌋₊ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hA)

theorem width_le (hA : A ≤ D) (h : m ≤ n) : ⌊A*m⌋₊ ≤ D*n := by
  rw [← Nat.floor_natCast (R:=ℝ) (D*n),Nat.cast_mul]
  exact Nat.floor_mono ((mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg _)))

theorem boxes_mono (hA : 0 ≤ A) (hC : 0 ≤ C) : Monotone (boxes A C) := by
  intro m n h
  rw [boxes_eq,boxes_eq]
  exact product_subset_product (Icc_subset_Icc le_rfl (width_mono hA h))
    (Icc_subset_Icc le_rfl (width_mono hC h))

def potential (α A C : ℝ) (N h k : ℕ) :=
  side α N h ⌊A*k⌋₊ + side α N h ⌊C*k⌋₊

theorem new_box (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : A ≤ D) (hc : C ≤ D)
    (α : ℝ) (h : ℕ) (hk : k+n ≤ N) :
    ‖sumAt (chunk (boxes A C) k n) (phase α) h‖ ≤
      potential α A C (D*N) h (k+n) - potential α A C (D*N) h k := by
  rw [chunk,sumAt,sum_sdiff_eq_sub (boxes_mono hA hC (Nat.le_add_right k n)),
    boxes_eq,boxes_eq]
  exact variation α h (width_mono hA (Nat.le_add_right k n))
    (width_mono hC (Nat.le_add_right k n)) (width_le ha hk) (width_le hc hk)

theorem box_level (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : A ≤ D) (hc : C ≤ D)
    (α : ℝ) (h : ℕ) (he : q*n=N) :
    ∑ k ∈ range q, ‖sumAt (chunk (boxes A C) (k*n) n) (phase α) h‖ ≤
      2*major α (D*N) h := by
  let F (k : ℕ) := potential α A C (D*N) h (k*n)
  have hu (k : ℕ) (hk : k ∈ range q) :
      ‖sumAt (chunk (boxes A C) (k*n) n) (phase α) h‖ ≤ F (k+1)-F k := by
    simp only [F,add_mul,one_mul]
    refine new_box hA hC ha hc α h ?_
    simpa [add_mul,he] using Nat.mul_le_mul_right n (mem_range.mp hk)
  refine (sum_le_sum hu).trans ?_
  rw [sum_range_sub]
  have hz : F 0 = 0 := by simp [F,potential,side,segmentN]
  rw [hz,sub_zero, two_mul]
  simp only [F,potential,he]
  exact add_le_add (side_major α h (width_le ha le_rfl)) (side_major α h (width_le hc le_rfl))

theorem box_square (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : A ≤ D) (hc : C ≤ D)
    (α : ℝ) (h : ℕ) (he : q*n=N) :
    ∑ k ∈ range q, ‖sumAt (chunk (boxes A C) (k*n) n) (phase α) h‖^2 ≤
      4*major α (D*N) h^2 := by
  have ht := box_level hA hC ha hc α h he
  let f (k : ℕ) := ‖sumAt (chunk (boxes A C) (k*n) n) (phase α) h‖
  have hf (k : ℕ) : 0 ≤ f k := norm_nonneg _
  have hg := major_nn α (D*N) h
  calc
    _ ≤ ∑ k ∈ range q, 2*major α (D*N) h * f k := by
      refine sum_le_sum fun k hk => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((single_le_sum (f:=f) (fun i _ => hf i) hk).trans ht) (hf k)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*major α (D*N) h)).trans_eq
        (by ring)

end Centers

end BeyondBox.Pairs
