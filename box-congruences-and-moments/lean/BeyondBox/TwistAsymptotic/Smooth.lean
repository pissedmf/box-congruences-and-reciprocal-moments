module

public import BeyondBox.TwistAsymptotic.Surface
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# Smoothness of the collision quartic in characteristic zero
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- The two derivatives of Q vanish simultaneously only at the vertex.
The statement holds over every characteristic-zero extension. -/
theorem binary_smooth {K : Type*} [Field K] [CharZero K] {A B x y : K}
    (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hx : 3 * x ^ 2 * y + A * y ^ 3 = 0)
    (hy : x ^ 3 + 3 * A * x * y ^ 2 + 4 * B * y ^ 3 = 0) : x = 0 ∧ y = 0 := by
  by_cases hz : y = 0
  · subst y
    simpa using hy
  have ha : A * y ^ 2 = -3 * x ^ 2 := by
    apply mul_right_cancel₀ hz
    linear_combination hx
  have hb : 4 * B * y ^ 3 = 8 * x ^ 3 := by
    linear_combination hy - 3 * x * ha
  exfalso
  apply mul_ne_zero (show (16 : K) ≠ 0 by norm_num) (mul_ne_zero h (pow_ne_zero 6 hz))
  calc
    _ = 64 * (A * y ^ 2) ^ 3 + 27 * (4 * B * y ^ 3) ^ 2 := by ring
    _ = 0 := by rw [ha, hb]; ring

/-- Nonsingularity for the homogeneous equation, tested on both blocks
over arbitrary characteristic-zero fields. -/
def Smooth (A B u : ℚ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (x y z w : K),
    (u : K) ^ 2 * (3 * x ^ 2 * y + (A : K) * y ^ 3) = 0 →
    (u : K) ^ 2 * (x ^ 3 + 3 * (A : K) * x * y ^ 2 + 4 * (B : K) * y ^ 3) = 0 →
    3 * z ^ 2 * w + (A : K) * w ^ 3 = 0 →
    z ^ 3 + 3 * (A : K) * z * w ^ 2 + 4 * (B : K) * w ^ 3 = 0 →
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0

theorem smooth_of_disc {A B u : ℚ} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hu : u ≠ 0) :
    Smooth A B u := by
  intro K _ _ x y z w hx hy hz hw
  have hd : 4 * (A : K) ^ 3 + 27 * (B : K) ^ 2 ≠ 0 := by exact_mod_cast h
  have hu' : (u : K) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hu)
  obtain ⟨hx', hy'⟩ := binary_smooth hd (Or.resolve_left (mul_eq_zero.mp hx) hu')
    (Or.resolve_left (mul_eq_zero.mp hy) hu')
  exact ⟨hx', hy', binary_smooth hd hz hw⟩

end BeyondBox.TwistAsymptotic
