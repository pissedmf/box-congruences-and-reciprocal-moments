module

public import BeyondBox.Centers.Quadratic

/-!
# Variance cost of an increment of the difference list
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

open scoped ComplexConjugate

def chunk {ι : Type*} [DecidableEq ι] (s : ℕ → Finset ι) (k n : ℕ) :=
  s (k+n) \ s k

theorem pieces (k n : ℕ) :
    chunk index k n = diagonalStrip k n ∪ (Ioc 0 k ×ˢ Ioc k (k+n)) ∧
    Disjoint (diagonalStrip k n) (Ioc 0 k ×ˢ Ioc k (k+n)) := by
  constructor
  · ext z
    rw [chunk,Finset.mem_sdiff,Spectrum.index_mem,Spectrum.index_mem,mem_union,strip_iff,mem_product,mem_Ioc,mem_Ioc]
    omega
  apply disjoint_left.mpr
  intro z hz hz'
  exact (strip_iff.mp hz).1.not_ge (mem_Ioc.mp (mem_product.mp hz').1).2

theorem split_quadratic (α : ℝ) (k n h : ℕ) :
    sumAt (chunk index k n) (delta α) h =
    triangle α k n h + conj (quad α 0 k h) * quad α k n h := by
  have hc := crossed α 0 k k n h
  rw [zero_add] at hc
  rw [(pieces k n).1,← hc,sumAt,sum_union (pieces k n).2]
  rfl

theorem major_nn (α : ℝ) (N h : ℕ) : 0 ≤ major α N h :=
  (Nat.cast_nonneg _).trans (major_ge ..)

theorem quadratic_cost (hk : k ≤ N) (hn : n ≤ N) (α : ℝ) (h : ℕ) :
    ‖sumAt (chunk index k n) (delta α) h‖^2 ≤
      10*major (2*α) n h * major (2*α) N h := by
  have hn' := major_nn (2*α) n h
  have hm := major_nn (2*α) N h
  have hs := major_mono (2*α) h hn
  have ht := major_mono (2*α) h hk
  rw [split_quadratic]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul,Complex.norm_conj]
  have h₁ := mul_le_mul (quad_le α k n h)
    ((quad_le α 0 k h).trans (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤2)))
    (sq_nonneg _) (by positivity)
  have h₂ := mul_le_mul (triangle_major α k n h) ((triangle_major α k n h).trans hs)
    (norm_nonneg _) hn'
  nlinarith [sq_nonneg (‖triangle α k n h‖ - ‖quad α 0 k h‖ * ‖quad α k n h‖)]

end Centers

end BeyondBox.Pairs
