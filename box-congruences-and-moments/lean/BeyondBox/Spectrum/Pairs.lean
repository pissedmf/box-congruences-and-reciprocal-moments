module

public import BeyondBox.Truncation.Tail
public import BeyondBox.Dimension.Exact

/-!
# Counting conventions and normalization
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

theorem index_mem {z : ℕ × ℕ} : z ∈ index N ↔ 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ N := by
  obtain ⟨i,j⟩ := z
  simp only [index,Limit.mem_pairs,and_true]

theorem P_eq (N : ℕ) : P N = ((N:ℝ)^2-N)/2 := by
  let s := segmentN N
  let B (i j : ℕ) := if i < j then (1:ℝ) else 0
  have he : P N = ∑ i ∈ s, ∑ j ∈ s, B i j := by
    have hh : index N = (s ×ˢ s).filter fun z => z.1 < z.2 := by
      ext z
      simp only [index_mem,mem_filter,mem_product,s,seg]
      omega
    rw [P,hh,← sum_boole,sum_product]
  have hf (i j : ℕ) : B i j + B j i = 1-(if j = i then (1:ℝ) else 0) := by
    unfold B
    split_ifs <;> norm_num
    all_goals omega
  have ht : P N + P N = ∑ i ∈ s, ∑ j ∈ s, (B i j + B j i) := by
    simp_rw [sum_add_distrib]
    rw [sum_comm (f:=fun i j => B j i),he]
  have hd (i : ℕ) (hi : i ∈ s) : ∑ j ∈ s, (B i j + B j i) = (N:ℝ)-1 := by
    simp_rw [hf,sum_sub_distrib]
    simp [hi,show s.card = N from segment_card _]
  rw [sum_congr rfl hd,sum_const,nsmul_eq_mul,show s.card = N from segment_card _] at ht
  linarith

theorem P_nn (N : ℕ) : 0 ≤ P N := by unfold P; positivity

def left (neg : Bool) (p : ℝ) := if neg then -p else 0

def C (neg : Bool) (N : ℕ) (p x : ℝ) := pair N (left neg p) p x

theorem C_nn (neg : Bool) (N : ℕ) (p x : ℝ) : 0 ≤ C neg N p x :=
  sum_nonneg fun _ _ => hit_nn ..

theorem pair_mono (hm : M ≤ N) {v : ℝ} (h : ∀ i ∈ index M, inside x u p (gap i) →
    inside y v q (gap i)) : pair M u p x ≤ pair N v q y := by
  have he : index M ⊆ index N := fun i hi =>
    index_mem.mpr (by have := index_mem.mp hi; omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he (fun i _ _ => hit_nn v q (gap i) y))
  refine sum_le_sum fun i hi => ?_
  unfold hit
  split
  next hh => rw [ite_eq_left (h i hi hh)]
  split <;> norm_num

theorem C_mono (neg : Bool) (x : ℝ) (hm : M ≤ N) (hp : p ≤ q) : C neg M p x ≤ C neg N q x := by
  refine pair_mono hm ?_
  rintro i _ ⟨z,hz⟩
  refine ⟨z,?_⟩
  cases neg <;> simp [left] at hz ⊢ <;> constructor <;> linarith

end Spectrum

end BeyondBox.Pairs
