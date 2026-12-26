module

public import BeyondBox.Specialization.Dominance

/-!
# Explicit separation of the three costs in the good-prime criterion
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Specialization

variable {d D T L Y : ℕ}

theorem cost_small (hd : d ≤ D) (hT : T ≤ Y) (hy : 0 < Y) (hl : 1 < L)
    (hs : 16 * D^2 * Y ≤ L) (ht : 16 * D^2 * T ≤ Y)
    (hk : 32 * D * Real.log Y ≤ Real.log L) :
    cost d Y L (L^(2*D)) T < L * Real.log L := by
  have hd' : (d : ℝ) ≤ D := by exact_mod_cast hd
  have hT' : (T : ℝ) ≤ Y := by exact_mod_cast hT
  have hs' : 16 * (D : ℝ)^2 * Y ≤ L := by exact_mod_cast hs
  have ht' : 16 * (D : ℝ)^2 * T ≤ Y := by exact_mod_cast ht
  have hx := Real.log_pos (show (1:ℝ) < L by exact_mod_cast hl)
  have hx' := log_nn Y
  have hYL : 0 < (Y : ℝ) := by positivity
  have hLL := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr (by omega : 0 < L)) hx
  unfold cost
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ (D : ℝ) * (((Y : ℝ) + Y) * (2 * D * Real.log L) +
          2 * (4 * L * Real.log Y + (T : ℝ) * (L * (2 * D * Real.log L)) / Y)) := by
            gcongr
    _ = 16 * (D : ℝ)^2 * Y * Real.log L / 4 +
        L * (32 * D * Real.log Y) / 4 +
        16 * D^2 * T * (L * Real.log L) / (4 * (Y : ℝ)) := by ring
    _ ≤ L * Real.log L / 4 + L * Real.log L / 4 +
        Y * (L * Real.log L) / (4 * (Y : ℝ)) := by gcongr
    _ < _ := by
      rw [show (Y : ℝ) * (L * Real.log L) / (4 * Y) = L * Real.log L / 4 by field_simp]
      linarith

def lengthExp (D a b : ℕ) := 1 + a + b + 32*D*a

def upperExp (D a b : ℕ) := lengthExp D a b * (2*D)

theorem log_separation (D a b M : ℕ) :
    32 * D * Real.log (M^a : ℕ) ≤ Real.log (M^lengthExp D a b : ℕ) := by
  rw [Nat.cast_pow,Nat.cast_pow, Real.log_pow, Real.log_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (log_nn _)
  exact_mod_cast (show 32*D*a ≤ lengthExp D a b by unfold lengthExp; omega)

theorem scale_up {M A j k : ℕ} (ha : A ≤ M) (hm : 1 ≤ M) (hl : j < k) :
    A * M^j ≤ M^k := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ ha).trans (by rw [← pow_succ]; exact pow_le_pow_right₀ hm hl)

end BeyondBox.Specialization
