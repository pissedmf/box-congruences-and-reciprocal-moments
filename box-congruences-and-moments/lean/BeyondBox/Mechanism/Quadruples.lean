module

public import BeyondBox.Mechanism.Fibers

/-!
# The fourth factorial moment of exact square congruences
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Multiplicity

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

open Spectrum Correlation

variable {d e w g q v G : ℕ} {B A : ℝ}

abbrev Four := Σ _ : ℕ × ℕ, ℕ × ℕ

def separate (a b : ℕ × ℕ) :=
  b.1 ≠ b.2 ∧ a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

def quadruples (N q : ℕ) : Finset Four :=
  (starts N q).sigma fun a =>
    (roots N q a.1 ×ˢ roots N q a.1).filter (separate a)

def total (N q : ℕ) : ℝ := (quadruples N q).card

theorem total_nonempty (h : 0 < total N q) : (starts N q).Nonempty := by
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos.mp h)
  exact ⟨z.1,(mem_sigma.mp hz).1⟩

theorem quad_cost (hq : 0 < q) (hg : Largest q g) (h : Few N A)
    (hh : 0 < total N q) :
    total N q ≤ 2*((N:ℝ)^2/q*A) * (A*(2*N*g/q+3))^2 := by
  have hd := h q (seg.mpr ⟨hq,small_modulus (total_nonempty hh)⟩)
  rw [total,quadruples,card_sigma,Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pair_cost hq h)
    (sq_nonneg (A*(2*N*g/(q:ℝ)+3))))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
  rw [card_product,← sq,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((roots_bound hq hg N i.1).trans (mul_le_mul_of_nonneg_right hd (by positivity))) 2

theorem many_forces (hN : 0 < N) (hq : 0 < q) (hg : Largest q g) (hc : 0 < c)
    (h : Few N A) (ha : 0 < A) (hh : c*N ≤ total N q) :
    (q:ℝ) ≤ 50*A^3/c*N ∨ (q:ℝ)^3 ≤ 50*A^3/c*N^3*g^2 := by
  have hr : (0:ℝ) < q := by positivity
  have hv := hh.trans (quad_cost hq hg h (by exact lt_of_lt_of_le (by positivity) hh))
  rcases le_total ((N:ℝ)*g/q) 1 with hl | hl
  · left
    have hb : 2*(N:ℝ)*g/q+3 ≤ 5 := by field_simp at hl ⊢; linarith
    have he := hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hb ha.le) 2) (by positivity))
    field_simp at he ⊢
    linarith
  right
  have hb : 2*(N:ℝ)*g/q+3 ≤ 5*N*g/q := by field_simp at hl ⊢; linarith
  have he := hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hb ha.le) 2) (by positivity))
  field_simp at he ⊢
  linarith

end Multiplicity

end BeyondBox.Pairs
