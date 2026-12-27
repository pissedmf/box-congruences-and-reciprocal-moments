module

public import BeyondBox.TwistLogTest.Data

/-!
# Uniform powers in the integer parameter and the moving height bound
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

lemma moving_threshold {y n a d : ℕ} {α K t : ℝ}
    (hy : 1 < y) (hn : 40 ≤ n) (ha : 0 < α) (hna : 1 ≤ n*α)
    (hK : K ≤ Real.log y)
    (ha0 : y^(4*n) ≤ a) (ha1 : a ≤ (y^(n+2))^4) (hd : (y^(4*n))^4 ≤ d)
    (ht : |t - Real.log a / 2| ≤ K) :
    0 < t ∧ t ≤ (1/8 + α) * Real.log d := by
  have hy0 : 0 < y := by omega
  have hx := Real.log_pos (show 1 < (y:ℝ) by exact_mod_cast hy)
  have hn' : (40:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < a := (pow_pos hy0 _).trans_le ha0
  have h1 := Real.log_le_log
    (by positivity : (0:ℝ) < ↑(y^(4*n))) (Nat.cast_le.mpr ha0)
  have h2 := Real.log_le_log
    (by positivity : (0:ℝ) < a) (Nat.cast_le.mpr ha1)
  have h3 := Real.log_le_log
    (by positivity : (0:ℝ) < ↑((y^(4*n))^4)) (Nat.cast_le.mpr hd)
  simp only [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat] at h1 h2 h3
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  constructor
  · linarith [mul_le_mul_of_nonneg_right hn' hx.le]
  · linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1/8 + α),
      mul_le_mul_of_nonneg_right hna hx.le]

structure RangeOK (W y n : ℕ) : Prop where
  large : 104000000 ≤ y
  modulus_le : W ≤ y
  power : 40 ≤ n

lemma RangeOK.greater {W y n : ℕ} (h : RangeOK W y n) : 1 < y := by
  have := h.large
  omega

lemma RangeOK.width {W y n : ℕ} (h : RangeOK W y n) :
    104000000*W*((W*y)^4)^4 ≤ y^(4*n) := by
  calc
    _ ≤ y*y*((y*y)^4)^4 := Nat.mul_le_mul (Nat.mul_le_mul h.large h.modulus_le)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h.modulus_le) _) _)
    _ = y^34 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by have := h.greater; omega) (by have := h.power; omega)

lemma RangeOK.max_modulus {W y n m : ℕ} (h : RangeOK W y n) (hm : m ≤ (W*y)^4) :
    m ≤ y^8 := by
  calc
    _ ≤ (W*y)^4 := hm
    _ ≤ (y*y)^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h.modulus_le) _
    _ = y^8 := by ring

lemma RangeOK.max_height {W y n m : ℕ} (h : RangeOK W y n) (hm : m ≤ (W*y)^4) :
    32*W*side (y^(4*n)) m ≤ (y^(n+2))^4 := by
  have ht : Nat.sqrt m ≤ y^4 := by
    have h' : m ≤ (y^4)^2 := (h.max_modulus hm).trans_eq (by ring)
    exact (Nat.sqrt_le_sqrt h').trans_eq (Nat.sqrt_eq' _)
  have hw := h.modulus_le
  have hl : 32 ≤ y := by have := h.large; omega
  calc
    _ ≤ y*y*(y^(4*n)*y^4) := by unfold side; gcongr
    _ = y^(4*n)*y^6 := by ring
    _ ≤ y^(4*n)*y^8 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by decide))
    _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; omega

lemma RangeOK.error {W y n C : ℕ} (h : RangeOK W y n) (hc : C ≤ y) :
    (y^8)^2 * (C * (y^(n+2))^7) ≤ (y^(4*n))^2 := by
  calc
    _ ≤ (y^8)^2 * (y * (y^(n+2))^7) := by gcongr
    _ = y^16 * y^(1+(n+2)*7) := by rw [pow_add y 1 ((n+2)*7), pow_one, pow_mul y (n+2), ← pow_mul y 8]
    _ ≤ _ := by
      rw [← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by have := h.greater; omega) (by have := h.power; omega)

end BeyondBox.TwistLogTest
