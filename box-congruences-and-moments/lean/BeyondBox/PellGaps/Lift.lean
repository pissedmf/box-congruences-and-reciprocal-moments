module

public import BeyondBox.PellGaps.Orbit

/-!
# Simultaneous lifting of odd divisors of Pell coordinates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

namespace Orbit
variable (P : Orbit)

theorem X_triple (t : ℕ) : P.X (3*t) = P.X t * (4 * P.X t ^ 2 - 3) := by
  rw [show 3*t = 2*t+t by omega, P.X_add, P.X_double, P.Y_double]
  linear_combination -2 * P.X t * P.pell t

theorem Y_triple (t : ℕ) : P.Y (3*t) = P.Y t * (4 * P.X t ^ 2 - 1) := by
  rw [show 3*t = 2*t+t by omega, P.Y_add, P.X_double, P.Y_double]
  ring

theorem X_shift_sub (n t : ℕ) : P.X (n + 2*t) = - P.X n + 2 * P.X t * P.X (n+t) := by
  rw [P.X_add, P.X_double, P.Y_double, P.X_add]
  ring

theorem X_shift_add (n t : ℕ) : P.X (n + 2*t) = P.X n + 2 * P.d * P.Y t * P.Y (n+t) := by
  rw [P.X_add, P.X_double, P.Y_double, P.Y_add]
  linear_combination 2 * P.X n * P.pell t

theorem Y_shift (n t : ℕ) : P.Y (n + 2*t) = P.Y n + 2 * P.Y t * P.X (n+t) := by
  rw [P.Y_add, P.X_double, P.Y_double, P.X_add]
  linear_combination 2 * P.Y n * P.pell t

theorem X_even_mod_X (j t : ℕ) : ∃ a : ℤ, P.X (2*j*t) = (-1)^j + P.X t * a := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨2 * P.X (2*j*t+t) - a, ?_⟩
    rw [show 2*(j+1)*t = 2*j*t + 2*t by ring, P.X_shift_sub, ha, pow_succ]
    ring

theorem X_even_mod_Y (j t : ℕ) : ∃ a : ℤ, P.X (2*j*t) = 1 + P.Y t * a := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨2 * P.d * P.Y (2*j*t+t) + a, ?_⟩
    rw [show 2*(j+1)*t = 2*j*t + 2*t by ring, P.X_shift_add, ha]
    ring

theorem X_odd_expansion (j t : ℕ) : ∃ a : ℤ,
    P.X ((2*j+1)*t) = P.X t * ((-1)^j * (2*(j : ℤ)+1) + P.X t * a) := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := P.X_even_mod_X (j+1) t
    refine ⟨2*b - a, ?_⟩
    rw [show (2*(j+1)+1)*t = (2*j+1)*t + 2*t by ring, P.X_shift_sub, ha,
      show (2*j+1)*t + t = 2*(j+1)*t by ring, hb, pow_succ]
    push_cast
    ring

theorem Y_odd_expansion (j t : ℕ) : ∃ a : ℤ,
    P.Y ((2*j+1)*t) = P.Y t * (2*(j : ℤ)+1 + P.Y t * a) := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := P.X_even_mod_Y (j+1) t
    refine ⟨a + 2*b, ?_⟩
    rw [show (2*(j+1)+1)*t = (2*j+1)*t + 2*t by ring, P.Y_shift, ha,
      show (2*j+1)*t + t = 2*(j+1)*t by ring, hb]
    push_cast
    ring

theorem X_lift {r : ℤ} {t m : ℕ} (hm : Odd m) (hr : r ∣ P.X t) (hrm : r ∣ (m : ℤ)) :
    P.X t * r ∣ P.X (m*t) := by
  obtain ⟨j,rfl⟩ := hm
  obtain ⟨a,ha⟩ := P.X_odd_expansion j t
  push_cast at hrm
  rw [ha]
  exact mul_dvd_mul_left _ (dvd_add (dvd_mul_of_dvd_right hrm _) (dvd_mul_of_dvd_left hr _))

theorem Y_lift {r : ℤ} {t m : ℕ} (hm : Odd m) (hr : r ∣ P.Y t) (hrm : r ∣ (m : ℤ)) :
    P.Y t * r ∣ P.Y (m*t) := by
  obtain ⟨j,rfl⟩ := hm
  obtain ⟨a,ha⟩ := P.Y_odd_expansion j t
  push_cast at hrm
  rw [ha]
  exact mul_dvd_mul_left _ (dvd_add hrm (dvd_mul_of_dvd_left hr _))

theorem X_dvd {m : ℕ} (hm : Odd m) (t : ℕ) : P.X t ∣ P.X (m*t) := by
  simpa using P.X_lift hm (one_dvd (P.X t)) (one_dvd _)

theorem Y_dvd {m : ℕ} (hm : Odd m) (t : ℕ) : P.Y t ∣ P.Y (m*t) := by
  simpa using P.Y_lift hm (one_dvd (P.Y t)) (one_dvd _)

/-- Simultaneously lift odd factors of the two coordinates by the same exponent. -/
theorem lift_both {r s : ℤ} {t : ℕ} (ht : Odd t) (hr : r ∣ P.X t) (hs : s ∣ P.Y t)
    (hrp : 0 < r) (hsp : 0 < s) (hro : Odd r) (hso : Odd s) (i : ℕ) :
    ∃ n : ℕ, Odd n ∧ P.X t * r ^ i ∣ P.X n ∧ P.Y t * s ^ i ∣ P.Y n := by
  let m := (r*s).toNat
  have hm : (m : ℤ) = r*s := Int.toNat_of_nonneg (mul_pos hrp hsp).le
  have ho : Odd m := by
    have hv : Odd (m : ℤ) := hm.symm ▸ hro.mul hso
    exact_mod_cast hv
  induction i with
  | zero => exact ⟨t, ht, by simp⟩
  | succ i ih =>
    obtain ⟨n,hn,hx,hy⟩ := ih
    refine ⟨m*n, ho.mul hn, ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc]
      exact (mul_dvd_mul_right hx r).trans
        (P.X_lift ho ((hr.trans (dvd_mul_right _ _)).trans hx) (by rw [hm]; exact dvd_mul_right _ _))
    · rw [pow_succ, ← mul_assoc]
      exact (mul_dvd_mul_right hy s).trans
        (P.Y_lift ho ((hs.trans (dvd_mul_right _ _)).trans hy) (by rw [hm]; exact dvd_mul_left _ _))

end Orbit
end BeyondBox.PellGaps
