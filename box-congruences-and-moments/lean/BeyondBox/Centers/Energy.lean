module

public import BeyondBox.Centers.Rescale
public import BeyondBox.Centers.ProductLevel

/-!
# Common moment bounds for the two lists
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

variable {ι : Type*} [DecidableEq ι] {S : ℕ → Finset ι} {ξ : ι → ℝ}

structure Energy (S : ℕ → Finset ι) (ξ : ι → ℝ) (θ A : ℝ) (D : ℕ) : Prop where
  dim : 0 < D
  factor_bound : 1 ≤ factor θ A D
  linear_bound : ∀ {m N : ℕ} {B : ℝ}, 0 < m → 0 < N → Loss m (D*N) B → H (D*N) ≤ B →
    ∑ h ∈ segmentN m, ‖sumAt (S N) ξ h‖ ≤
      715*B^4*((D*N:ℕ):ℝ)*(m+cap θ A m (D*N))
  level_bound : ∀ {m N : ℕ} {B : ℝ}, 0 < m → 0 < N → Loss m (D*N) B → H (D*N) ≤ B →
    ∀ q n : ℕ, q*n=N →
      ∑ h ∈ segmentN m, ∑ k ∈ range q, ‖sumAt (chunk S (k*n) n) ξ h‖^2 ≤
        233530*B^4*((D*N:ℕ):ℝ)^2*(m+cap θ A m (D*N)^2)

theorem direct_bound (ha : Quality α θ A) (hm : 0 < m) (hN : 0 < N)
    (hl : Loss m N B) (hb : H N ≤ B) (f : ℕ → ℝ) (hf : ∀ h, f h ≤ major α N h) :
    ∑ h ∈ segmentN m, f h ≤ 715*B^4*(N:ℝ)*(m+cap θ A m N) := by
  have hc := ha.cap_pos hm hN
  have h₁ := hl.one
  exact (sum_le_sum fun i _ => hf i).trans ((major_sum ha hm hN hl hb).trans
    (by gcongr; norm_num))

theorem quadratic_energy (ha : Quality α θ A) : Energy index (delta α) θ (2*A) 1 := by
  refine ⟨by decide,factor_one ha.double.one ha.small (by decide),?_,?_⟩
  · intro m N B hm hN hl hb
    rw [one_mul] at hl hb ⊢
    refine direct_bound ha.double hm hN hl hb _ fun h => ?_
    rw [← diagonal_zero]
    exact triangle_major α 0 N h
  intro m N B hm hN hl hb q n he
  rw [one_mul] at hl hb ⊢
  exact level_squares ha hm hN hl hb he

theorem product_energy (ht : Quality α θ U) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hD : 0 < D) (ha : A ≤ D) (hc : C ≤ D) : Energy (boxes A C) (phase α) θ U D := by
  refine ⟨hD,factor_one ht.one ht.small hD,?_,?_⟩
  · intro m N B hm hN hl hb
    refine direct_bound ht hm (by positivity) hl hb _ fun h => ?_
    rw [boxes_eq]
    exact (rectangle_le α h _ (width_le hc le_rfl)).trans (side_major _ _ (width_le ha le_rfl))
  intro m N B hm hN hl hb q n he
  have ht' := sum_le_sum (s:=segmentN m) fun h _ => box_square hA hC ha hc α h he
  rw [← mul_sum] at ht'
  refine ht'.trans ((mul_le_mul_of_nonneg_left (major_squares ht hm (by positivity) hl hb)
    (by norm_num : (0:ℝ)≤4)).trans ?_)
  rw [← mul_assoc 4,← mul_assoc 4,← mul_assoc 4]
  gcongr
  norm_num

end Centers

end BeyondBox.Pairs
