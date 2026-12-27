module

public import BeyondBox.TwistAsymptotic.Point
public import Mathlib.RingTheory.Coprime.Lemmas
public import BeyondBox.TwistDirections.Sieve

/-!
# The exact square part in the twist equation
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- Integral quartic at the reduced representative (numerator, denominator). -/
def rawQ (A B : ℤ) (x : ℚ) : ℤ :=
  (x.den : ℤ) * (x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3)

theorem rawQ_chart (A B : ℤ) (x : ℚ) :
    (rawQ A B x : ℚ) = quartic A B x.num x.den := by
  simp [rawQ, quartic]

theorem den_mul (x : ℚ) : (x.den : ℚ) * x = x.num := by
  rw [mul_comm]
  exact (eq_div_iff (by exact_mod_cast x.den_ne_zero)).mp (Rat.num_div_den x).symm

theorem rawQ_homogeneous (A B : ℤ) (x : ℚ) :
    (rawQ A B x : ℚ) = (x.den : ℚ) ^ 4 * cubic A B x := by
  rw [rawQ_chart]
  have he := quartic_scale A B x 1 (x.den : ℚ)
  rw [den_mul, mul_one, show quartic A B x 1 = cubic A B x by simp [quartic, cubic]] at he
  exact he

/-- The squarefree twist parameter clears the denominator of a rational
square without introducing an additional square factor. -/
theorem integral_scaled_square {d : ℕ} {n : ℤ} {t : ℚ} (hd : Squarefree d)
    (hn : n ≠ 0) (ht : (n : ℚ) = (d : ℚ) * t ^ 2) :
    ∃ m : ℕ, 0 < m ∧ n = (d : ℤ) * (m : ℤ) ^ 2 := by
  have he : n * (t.den : ℤ) ^ 2 = (d : ℤ) * t.num ^ 2 := by
    have hq : (n : ℚ) * (t.den : ℚ) ^ 2 = (d : ℚ) * (t.num : ℚ) ^ 2 := by
      rw [ht, mul_assoc, ← mul_pow, mul_comm t, den_mul]
    exact_mod_cast hq
  have hdiv : (t.den : ℤ) ^ 2 ∣ (d : ℤ) := by
    have hc : IsCoprime ((t.den : ℤ) ^ 2) (t.num ^ 2) := (Rat.isCoprime_num_den t).symm.pow
    exact hc.dvd_of_dvd_mul_right ⟨n, he.symm.trans (mul_comm _ _)⟩
  have hu : IsUnit (t.den : ℤ) :=
    (Int.squarefree_natCast.mpr hd) _ (by rw [← sq]; exact hdiv)
  have ht1 : t.den = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hu
  have hi : n = (d : ℤ) * (t.num.natAbs : ℤ) ^ 2 := by
    simpa [ht1, sq_abs] using he
  refine ⟨t.num.natAbs, Nat.pos_of_ne_zero ?_, hi⟩
  intro h
  exact hn (by simpa [h] using hi)

def isSquarePart (n : ℤ) (m : ℕ) : Prop :=
  0 < m ∧ ∃ d : ℕ, Squarefree d ∧ n = (d : ℤ) * (m : ℤ) ^ 2

def squarePart (n : ℤ) : ℕ :=
  if h : ∃ m, isSquarePart n m then h.choose else 0

theorem squarePart_eq {n : ℤ} {m : ℕ} (h : isSquarePart n m) :
    squarePart n = m := by
  have he : ∃ m, isSquarePart n m := ⟨m, h⟩
  simp only [squarePart, he, ↓reduceDIte]
  obtain ⟨hk, d, hd, hdk⟩ := he.choose_spec
  obtain ⟨hm, e, hsf, hem⟩ := h
  have heq : d * he.choose ^ 2 = e * m ^ 2 := by exact_mod_cast hdk.symm.trans hem
  apply Nat.dvd_antisymm
  · rw [← TwistDirections.square_divisibility hsf hm hk, ← heq]
    exact dvd_mul_left _ _
  · rw [← TwistDirections.square_divisibility hd hk hm, heq]
    exact dvd_mul_left _ _

theorem point_squarePart {A B : ℤ} {height : ℕ → ℚ → ℝ} {C α X : ℝ} {d : ℕ} {x : ℚ}
    (g : HeightData A B height C) (hd : d ∈ positiveTwists X)
    (hx : x ∈ pointRows A B height C α X d) :
    0 < squarePart (rawQ A B x) ∧
      rawQ A B x = (d : ℤ) * (squarePart (rawQ A B x) : ℤ) ^ 2 := by
  obtain ⟨hp, _, hs⟩ := positiveTwists_mem.mp hd
  obtain ⟨⟨y, hy⟩, hh, _⟩ := (pointRows_mem g hd).mp hx
  have hf : cubic A B x ≠ 0 := fun he => hh.ne' (g.nonbranch d hp hs x he)
  have hn : rawQ A B x ≠ 0 := by
    have hq : (rawQ A B x : ℚ) ≠ 0 := by
      rw [rawQ_homogeneous]
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast x.den_ne_zero)) hf
    exact_mod_cast hq
  have hv : (rawQ A B x : ℚ) = (d : ℚ) * ((x.den : ℚ) ^ 2 * y) ^ 2 := by
    rw [rawQ_homogeneous, ← hy]
    ring
  obtain ⟨m, hm, he⟩ := integral_scaled_square hs hn hv
  rw [squarePart_eq (show isSquarePart (rawQ A B x) m from ⟨hm, d, hs, he⟩)]
  exact ⟨hm, he⟩

end BeyondBox.TwistAsymptotic
