module

public import BeyondBox.DoublePell.Examples

/-!
# Polynomial and rational-coordinate versions of the two billiard theorems
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {d A : ℕ} {B C : ℤ} {α b : ℝ} {r : ℚ}

/-- An irrational root of an integral quadratic has a representative with denominator 2A. -/
theorem polynomial_field (hi : Irrational α) (hA : 0 < A)
    (he : (A : ℝ)*α^2 + B*α + C = 0) :
    ∃ d : ℕ, 0 < d ∧ ¬ IsSquare d ∧ InField d α := by
  let z := ((2*A : ℕ) : ℝ)*α + B
  let D := B^2 - 4*(A : ℤ)*C
  have hir : Irrational z := (hi.natCast_mul (show 2*A ≠ 0 by positivity)).add_intCast B
  have hz : z^2 = (D : ℝ) := by
    unfold z D
    push_cast
    linear_combination 4*(A : ℝ)*he
  have hp : 0 < D := by
    exact_mod_cast ((sq_pos_of_ne_zero hir.ne_zero).trans_eq hz)
  have hd : (D.natAbs : ℝ) = z^2 := by
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos ((by exact_mod_cast hp : (0:ℝ) < D)),hz]
  have hs : ¬ IsSquare D.natAbs := by
    rintro ⟨k,hk⟩
    rw [hk,Nat.cast_mul,← sq] at hd
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd.symm with hk' | hk'
    · exact hir.ne_nat k hk'
    · exact hir.neg.ne_nat k (by rw [hk',neg_neg])
  refine ⟨D.natAbs,Int.natAbs_pos.mpr hp.ne',hs,?_⟩
  have ht : Real.sqrt D.natAbs = |z| := by rw [hd,Real.sqrt_sq_eq_abs]
  by_cases hn : z < 0
  · refine ⟨2*A,⟨-B,-1⟩,by positivity,?_⟩
    rw [posEmb_def,ht,abs_of_neg hn]
    dsimp
    push_cast
    unfold z
    push_cast
    ring
  · refine ⟨2*A,⟨-B,1⟩,by positivity,?_⟩
    rw [posEmb_def,ht,abs_of_nonneg (le_of_not_gt hn)]
    dsimp
    push_cast
    unfold z
    push_cast
    ring

theorem billiard_quadratic (hα : 0 < α) (hi : Irrational α) (hA : 0 < A)
    (he : (A : ℝ)*α^2 + B*α + C = 0) :
    ∃ c K L : ℝ, 0 < c ∧ 0 < K ∧ 0 < L ∧ ∀ N : ℕ, 2 ≤ N →
      c / N ≤ δ α N ∧ δ α N ≤ K * Real.exp (L * Real.sqrt (Real.log N)) / N := by
  obtain ⟨_,hd,hs,hf⟩ := polynomial_field hi hA he
  exact billiard_general hd hs hα hi hf

/-- The norm-two shape already implies field membership, irrationality and positivity. -/
theorem billiard_norm_two_shape (hd : 0 < d) (hs : ¬ IsSquare d) (hw : NormTwo d)
    (hr : 0 < r) (hb : InField d b) (hb0 : b ≠ 0) :
    InverseGaps ((r : ℝ)*Real.sqrt d*b^2) := by
  let α := (r : ℝ)*Real.sqrt d*b^2
  have hα : 0 < α := mul_pos (by positivity) (sq_pos_of_ne_zero hb0)
  obtain ⟨x,y,hxy⟩ := inField_iff.mp hb
  let X := 2*r*d*x*y
  let Y := r*(x^2 + (d : ℚ)*y^2)
  have he : α = (X : ℝ) + Real.sqrt d * (Y : ℝ) := by
    unfold α X Y
    rw [hxy]
    push_cast
    linear_combination (2*(r : ℝ)*x*y + (r : ℝ)*Real.sqrt d*(y : ℝ)^2) *
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  have hy : Y ≠ 0 := by
    have h0 : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! h
      exact hb0 (by rw [hxy,h.1,h.2]; simp)
    unfold Y
    rcases h0 with hx | hy <;> positivity
  have hi : Irrational α := by
    rw [he]
    exact ((irrational_sqrt_natCast_iff.mpr hs).mul_ratCast hy).ratCast_add X
  exact billiard_norm_two hd hs hα hi (inField_iff.mpr ⟨X,Y,he⟩) hw hr hb hb0 rfl

end BeyondBox.DoublePell
