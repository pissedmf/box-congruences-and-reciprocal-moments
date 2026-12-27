module

public import BeyondBox.HyperTranslate.Block
public import BeyondBox.HyperTranslate.Axis

/-!
# Summing the blocks and both coordinate axes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open HyperCompletion
open Pairs.Targets (progression progression_zero)

variable {q Q H K : ℕ} [NeZero Q] {a : ℤ} {L : ℕ → ℝ} {E : ℕ → ℕ → ℝ}

theorem common_bound {α : Type*} {S : Finset α} {f : α → ℝ} {B : ℝ}
    (h : ∀ x ∈ S, f x ≤ B) : (∑ x ∈ S, f x) ≤ (S.card:ℝ)*B := by
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

def innerMass (a : ℤ) (Q H K : ℕ) [NeZero Q] (p : ℕ) : ℝ :=
  ∑ h ∈ (univ : Finset (ZMod Q)).erase 0,
    ∑ k ∈ univ.erase 0, ‖amplitude a H K h k‖^p

theorem innerMass_shells (a : ℤ) (Q H K : ℕ) [NeZero Q] (p : ℕ) :
    innerMass a Q H K p = ∑ i ∈ levels Q, ∑ j ∈ levels Q,
      ∑ h ∈ shell Q (2^i), ∑ k ∈ shell Q (2^j), ‖amplitude a H K h k‖^p := by
  unfold innerMass
  rw [sum_shells]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [sum_shells]
  exact sum_comm

theorem inner_second (hl : Subpower L) (h : ShortBound L E)
    (h1 : 1 < Q) (hQ : Q ≤ q) (ha : IsCoprime a (Q:ℤ)) (hk : 0 < K)
    (he : 0 ≤ E Q K) (H : ℕ) :
    innerMass a Q H K 2 ≤ budget Q ^ 2 * (16 * tauMax q * L q *
      ((2*Q*(min H Q:ℕ):ℝ)^2 * Q/K + ((min H Q:ℕ):ℝ)^4 * E Q K)) := by
  rw [innerMass_shells, sq, mul_assoc]
  exact common_bound fun i _ => common_bound fun j _ =>
    squareBlock_le hl h h1 hQ ha hk he (by positivity) (by positivity) H

def spectral (a : ℤ) (Q H K : ℕ) [NeZero Q] (p : ℕ) : ℝ :=
  ∑ h : ZMod Q, ∑ k, ‖amplitude a H K h k‖^p

theorem spectral_split (a : ℤ) (Q H K : ℕ) [NeZero Q] (p : ℕ) :
    spectral a Q H K p =
      (H:ℝ)^(2*p) * ‖C a K (0:ZMod Q)‖^p +
      2 * ((H:ℝ)^p * ‖C a K (0:ZMod Q)‖^p *
        ∑ h ∈ (univ : Finset (ZMod Q)).erase 0, ‖progression h H‖^p) +
      innerMass a Q H K p := by
  let f := fun h k : ZMod Q => ‖amplitude a H K h k‖^p
  have hsplit (h : ZMod Q) : ∑ k, f h k = f h 0 + ∑ k ∈ univ.erase 0, f h k :=
    (add_sum_erase _ _ (mem_univ _)).symm
  change (∑ h, ∑ k, f h k) = _
  rw [← add_sum_erase _ _ (mem_univ 0)]
  simp_rw [hsplit]
  rw [sum_add_distrib]
  simp only [f, amplitude, innerMass, mul_zero, zero_mul, progression_zero, norm_mul,
    Complex.norm_natCast, mul_pow, pow_mul, mul_sum]
  have hsym (k : ZMod Q) : ‖progression k H‖^p * (H:ℝ)^p * ‖C a K (0:ZMod Q)‖^p =
      (H:ℝ)^p * ‖progression k H‖^p * ‖C a K (0:ZMod Q)‖^p := by ring
  simp_rw [hsym]
  simp only [← sum_mul, ← mul_sum]
  rw [← pow_mul, mul_comm 2 p, pow_mul]
  ring

theorem axis_bound (h1 : 1 < Q) (a : ℤ) (hk : 0 < K) (H : ℕ) :
    spectral a Q H K 2 ≤ (Q.divisors.card:ℝ)^2 *
      ((H:ℝ)^4 * (Q:ℝ)^2 / K^2 + 2*(H:ℝ)^2*Q^2) + innerMass a Q H K 2 := by
  rw [spectral_split]
  have hu := (C_zero_bound h1 a hk).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
  have hv := (C_zero_bound h1 a hk).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
  have he := (progression_energy Q H).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (min_le_right H Q)) (Nat.cast_nonneg _))
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (show 0 ≤ (H:ℝ)^4 by positivity)
  have hn := mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg (H:ℝ))) he
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  norm_num only [show 2*2=4 from rfl]
  simp only [div_eq_mul_inv, ← inv_pow] at hm hn ⊢
  linarith only [hm, hn]

end BeyondBox.HyperTranslate
