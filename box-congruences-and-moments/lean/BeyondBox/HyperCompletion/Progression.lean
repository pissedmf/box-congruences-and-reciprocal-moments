module

public import BeyondBox.HyperCompletion.Base

/-!
# Complete periods and exact Parseval for an interval
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Pairs.Size BeyondBox.Pairs.Targets
open scoped Classical

namespace BeyondBox.HyperCompletion

open ComplexConjugate

variable {Q : ℕ} [NeZero Q] {t : ZMod Q}

/-- Orthogonality in terms of the existing target progression character. -/
theorem orthogonal (x : ZMod Q) :
    ∑ u : ZMod Q, char (x * u) = if x = 0 then (Q : ℂ) else 0 :=
  BoxMoments.character_sum x

theorem char_neg (x : ZMod Q) : char (-x) = conj (char x) :=
  AddChar.map_neg_eq_conj _ _

theorem progression_mod (ht : t ≠ 0) (H : ℕ) : progression t H = progression t (H % Q) := by
  have he : char t ≠ 1 := fun h => ht (ZMod.injective_stdAddChar (h.trans at_zero.symm))
  rw [shifted, shifted, geom_sum_eq he, geom_sum_eq he, ← times, ← times, ZMod.natCast_mod]

theorem progression_trivial (t : ZMod Q) (H : ℕ) : ‖progression t H‖ ≤ H := by
  unfold progression
  exact (norm_sum_le _ _).trans_eq (by simp [unit, segment_card])

theorem progression_le (ht : t ≠ 0) (H : ℕ) : ‖progression t H‖ ≤ (min H Q : ℕ) := by
  rw [progression_mod ht]
  exact (progression_trivial _ _).trans (Nat.cast_le.mpr
    (le_min (Nat.mod_le _ _) (Nat.mod_lt _ (NeZero.pos Q)).le))

theorem norm_progression_range (t : ZMod Q) (H : ℕ) :
    ‖progression t H‖ = ‖∑ j ∈ range H, char ((j : ZMod Q)*t)‖ := by
  rw [shifted, norm_mul, unit, one_mul]
  congr 1
  exact sum_congr rfl fun j _ => by rw [mul_comm, times]

theorem progression_parseval {H : ℕ} (hH : H ≤ Q) :
    (∑ t : ZMod Q, ‖progression t H‖^2) = (Q : ℝ)*H := by
  apply Complex.ofReal_injective
  simp only [norm_progression_range, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.mul_conj', map_sum]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [mul_comm, ← nsmul_eq_mul, ← card_range H, ← sum_const]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  have eq (j : ℕ) (hj : j ∈ range H) :
      (∑ t : ZMod Q, char ((j : ZMod Q) * t) * conj (char ((i : ZMod Q) * t))) =
      if j = i then (Q : ℂ) else 0 := by
    simp only [← char_neg, ← addition, ← neg_mul, ← add_mul, orthogonal, ← sub_eq_add_neg,
      sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hH),
      Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hH)]
  rw [sum_congr rfl eq]
  simp [hi]

theorem progression_energy (Q : ℕ) [NeZero Q] (H : ℕ) :
    (∑ t ∈ (univ : Finset (ZMod Q)).erase 0, ‖progression t H‖^2) ≤
      (Q : ℝ) * (min H Q : ℕ) := by
  calc
    _ = ∑ t ∈ (univ : Finset (ZMod Q)).erase 0, ‖progression t (H % Q)‖^2 :=
      sum_congr rfl fun t ht => by rw [progression_mod (mem_erase.mp ht).1]
    _ ≤ ∑ t : ZMod Q, ‖progression t (H % Q)‖^2 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = (Q : ℝ)*(H % Q : ℕ) := progression_parseval (Nat.mod_lt _ (NeZero.pos Q)).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (le_min (Nat.mod_le _ _) (Nat.mod_lt _ (NeZero.pos Q)).le)) (Nat.cast_nonneg Q)

end BeyondBox.HyperCompletion
