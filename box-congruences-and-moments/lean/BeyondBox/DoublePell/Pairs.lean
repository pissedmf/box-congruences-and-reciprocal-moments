module

public import BeyondBox.DoublePell.Spectrum

/-!
# From two signed integer products to a rectangular level gap
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {α T : ℝ} {a b c d : ℤ}

private theorem ordered_squares (ha : |(a : ℝ)| ≤ T) (hb : |(b : ℝ)| ≤ |(a : ℝ)|)
    (ha' : a ≠ 0) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m : ℝ) ≤ 3*T ∧ (n : ℝ) ≤ 3*T ∧
      (m : ℝ)^2 - (n : ℝ)^2 = 8 * (a : ℝ) * b := by
  have hnz : 0 < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha')
  have hp : 2*a+b ≠ 0 := by
    intro h
    have h' : (b : ℝ) = -(2*a) := by exact_mod_cast (show b = -(2*a) by omega)
    rw [h',abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
    linarith
  have hm : 2*a-b ≠ 0 := by
    intro h
    have h' : (b : ℝ) = 2*a := by exact_mod_cast (show b = 2*a by omega)
    rw [h',abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
    linarith
  refine ⟨(2*a+b).natAbs,(2*a-b).natAbs,Int.natAbs_pos.mpr hp,Int.natAbs_pos.mpr hm,?_,?_,?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  · rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  · rw [Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs,sq_abs,sq_abs]
    push_cast
    ring

/-- A signed version of the difference of squares identity. Zero products are allowed. -/
theorem signed_squares (hT : 1 ≤ T) (ha : |(a : ℝ)| ≤ T) (hb : |(b : ℝ)| ≤ T) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m : ℝ) ≤ 3*T ∧ (n : ℝ) ≤ 3*T ∧
      (m : ℝ)^2 - (n : ℝ)^2 = 8 * (a : ℝ) * b := by
  by_cases h : a*b = 0
  · refine ⟨1,1,by decide,by decide,by push_cast; linarith,by push_cast; linarith,?_⟩
    rw [mul_assoc,← Int.cast_mul,h]
    simp
  obtain ⟨ha',hb'⟩ := mul_ne_zero_iff.mp h
  rcases le_total |(b : ℝ)| |(a : ℝ)| with hle | hle
  · exact ordered_squares ha hle ha'
  · rw [mul_right_comm (8:ℝ)]
    exact ordered_squares hb hle hb'

/-- Integer product with bounded signed factors. -/
def Split (T : ℝ) (p : ℤ) : Prop :=
  ∃ a b : ℤ, |(a : ℝ)| ≤ T ∧ |(b : ℝ)| ≤ T ∧ a*b = p

/-- Rank constant independent of the four factors and of the scale. -/
theorem paired_gap (hα : 0 < α) (hi : Irrational α) :
    ∃ K : ℕ, 0 < K ∧ ∀ {T : ℝ} {N : ℕ} {p q : ℤ}, 1 ≤ T → (K : ℝ) * T^2 ≤ N →
      Split T p → Split T q → p ≠ 0 → δ α N ≤ 8 * |(p : ℝ) - α * q| := by
  obtain ⟨K,hK,h⟩ := δ_upper (b := α) hα (show (0:ℝ) < 3 by norm_num)
  refine ⟨K,hK,?_⟩
  rintro T N _ _ hT hN ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩ hp
  obtain ⟨s,n,hs,hn,hs',hn',hp'⟩ := signed_squares hT ha hb
  obtain ⟨m,r,hm,hr,hm',hr',hq'⟩ := signed_squares hT hc hd
  have hne : (m,n) ≠ (r,s) := by
    intro he
    have hns : n = s := congrArg Prod.snd he
    rw [hns,sub_self,mul_assoc,← Int.cast_mul] at hp'
    exact (mul_ne_zero (by norm_num : (8:ℝ) ≠ 0) (by exact_mod_cast hp)) hp'.symm
  have hu := h le_rfl le_rfl hi (sq_nonneg _) hN hm hn hr hs
  rw [Real.sqrt_sq (by linarith : 0 ≤ T)] at hu
  apply (hu hm' hn' hr' hs' hne).trans
  have he : level α m n - level α r s = -(8 * ((a*b : ℤ) - α * (c*d : ℤ))) := by
    unfold level
    push_cast
    linear_combination α * hq' - hp'
  rw [he,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]

end BeyondBox.DoublePell
