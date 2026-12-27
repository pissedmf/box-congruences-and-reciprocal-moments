module

public import BeyondBox.FieldParameters.Residue
public import BeyondBox.FieldParameters.Haar

/-!
# Tame relative losses and bounded wild discriminants give both envelopes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open MeasureTheory

namespace Residue
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {p : Nat.Primes} {m b : ℕ}
    {C : ℝ} (A : Residue μ p m b C)

def down : ℝ := if p.val ∣ b then -(A.wildBound:ℝ) else 0

def up (m b : ℕ) (p : Nat.Primes) : ℝ := if p.val ∣ b then (m:ℝ) else 0

theorem down_nonpos : A.down ≤ 0 := by
  unfold down
  split
  · exact neg_nonpos.mpr (by positivity)
  · exact le_rfl

theorem up_nonneg (m b : ℕ) (p : Nat.Primes) : 0 ≤ up m b p := by
  unfold up
  split <;> positivity

theorem exponents (y : Y) :
    A.down ≤ (A.v y:ℝ) - A.d y ∧
    (A.v y:ℝ) - A.d y ≤ up m b p + (m:ℝ) * A.k y := by
  by_cases hp : p.val ∣ b
  · rw [down, up, ite_eq_left hp, ite_eq_left hp]
    have hd : (A.d y:ℝ) ≤ A.wildBound := by exact_mod_cast A.wild hp y
    have hv : A.v y ≤ m + m * A.k y := by
      refine (A.bound y).trans ?_
      rw [show m + m * A.k y = m * (1 + A.k y) by ring]
      exact Nat.mul_le_mul_left _ (by unfold k; omega)
    have h : (A.v y:ℝ) ≤ (m:ℝ) + (m:ℝ) * A.k y := by exact_mod_cast hv
    exact ⟨by linarith [(by positivity : (0:ℝ) ≤ A.v y)],
      (sub_le_self _ (Nat.cast_nonneg _)).trans h⟩
  · rw [down, up, ite_eq_right hp, ite_eq_right hp, zero_add]
    obtain ⟨hl, hu⟩ := A.tame hp y
    refine ⟨sub_nonneg.mpr (by exact_mod_cast hl), sub_le_iff_le_add'.mpr ?_⟩
    unfold k
    exact_mod_cast hu

variable (B : ℕ)

def low : ℝ := (p.val : ℝ) ^ (2 * A.down / B)

def high (m B b : ℕ) (p : Nat.Primes) : ℝ := (p.val : ℝ) ^ (2 * up m b p / B)

theorem low_pos : 0 < A.low B := by
  unfold low
  have := p.property.pos
  positivity

theorem low_le : A.low B ≤ 1 := by
  refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.property.pos) ?_
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) A.down_nonpos) (by positivity)

theorem high_one (m B b : ℕ) (p : Nat.Primes) : 1 ≤ high m B b p := by
  have := up_nonneg m b p
  exact Real.one_le_rpow (by exact_mod_cast p.property.pos) (by positivity)

theorem good (hp : ¬p.val ∣ b) : A.low B = 1 ∧ high m B b p = 1 := by
  simp [low, high, down, up, hp]

theorem lower (y : Y) : A.low B ≤ localWeight B p (A.v y) (A.d y) := by
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.pos)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (A.exponents y).1
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity))

theorem upper (y : Y) : localWeight B p (A.v y) (A.d y) ≤
    high m B b p * ((p.val ^ A.k y : ℕ) : ℝ) ^ (2 * (m:ℝ)/ B) := by
  have hp : (1:ℝ) ≤ p.val := by exact_mod_cast p.property.pos
  have h₀ := zero_lt_one.trans_le hp
  rw [localWeight, high, Nat.cast_pow, ← Real.rpow_natCast_mul h₀.le, ← Real.rpow_add h₀]
  refine Real.rpow_le_rpow_of_exponent_le hp ?_
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (A.exponents y).2 (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : (0:ℝ) ≤ B)).trans_eq (by ring)

theorem ratio_power (y : Y) : localWeight B p (A.v y) (A.d y) = A.ratio y ^ (2 / (B:ℝ)) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [localWeight, ratio, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hp,
    ← Real.rpow_mul hp.le]
  congr 1
  ring

end Residue

end BeyondBox.FieldParameters
