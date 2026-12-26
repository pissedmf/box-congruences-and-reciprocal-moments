module

public import BeyondBox.Osculation.Order

/-!
# Two tangent columns with contact

A nonzero gradient entry of order at most b loses at most b orders,
even when neither entry is a unit.
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Generic BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Osculation

variable {R F : Type*} [CommRing R] [Field F] {e n : ℕ}

theorem cancel_order {P Q : F[X]} (h : ¬X ^ (e+1) ∣ P)
    (hx : X^(n+e) ∣ P*Q) : X^n ∣ Q := by
  induction e generalizing P with
  | zero =>
    rw [pow_one] at h
    exact prime_X.pow_dvd_of_dvd_mul_left n h hx
  | succ e ih =>
    by_cases h₀ : X ∣ P
    · obtain ⟨P,rfl⟩ := h₀
      rw [← Nat.add_assoc,pow_succ',mul_assoc X P Q] at hx
      rw [pow_succ'] at h
      exact ih (fun he => h (mul_dvd_mul_left _ he))
        ((mul_dvd_mul_iff_left (X_ne_zero (R := F))).mp hx)
    exact prime_X.pow_dvd_of_dvd_mul_left n h₀
      (dvd_trans (pow_dvd_pow _ (by omega : n ≤ n+e.succ)) hx)

theorem eliminate (A B x y z w : F[X])
    (h : ¬ X ^ (e+1) ∣ A ∨ ¬ X ^ (e+1) ∣ B)
    (h₁ : X^(n+e) ∣ A*x+B*y) (h₂ : X^(n+e) ∣ A*z+B*w) :
    X^n ∣ x*w-y*z := by
  rcases h with ha|hb
  · apply cancel_order ha
    rw [show A*(x*w-y*z)=(A*x+B*y)*w-y*(A*z+B*w) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)
  apply cancel_order hb
  rw [show B*(x*w-y*z)=x*(A*z+B*w)-(A*x+B*y)*z by ring]
  exact dvd_sub (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_left h₁ _)

theorem short (D : Derivation ℤ F F) (x y : F[X])
    (hx : x.natDegree ≤ n) (hy : y.natDegree ≤ e)
    (h : X^(n+e) ∣ derivative x * vary D y - derivative y * vary D x) :
    derivative x * vary D y = derivative y * vary D x := by
  by_cases hi : n+e=0
  · rw [derivative_of_natDegree_zero (by omega : x.natDegree = 0),
      derivative_of_natDegree_zero (by omega : y.natDegree = 0),zero_mul,zero_mul]
  apply sub_eq_zero.mp
  by_contra hu
  have h₁ := natDegree_le_of_dvd h hu
  rw [natDegree_X_pow] at h₁
  have h₂ := h₁.trans (natDegree_sub_le _ _)
  have h₃ := natDegree_mul_le (p := derivative x) (q := vary D y)
  have h₄ := natDegree_mul_le (p := derivative y) (q := vary D x)
  have h₅ := degree_vary D x
  have h₆ := degree_vary D y
  have h₇ := natDegree_derivative_le x
  have h₈ := natDegree_derivative_le y
  by_cases ha : x.natDegree = 0
  · rw [derivative_of_natDegree_zero ha,zero_mul,natDegree_zero] at h₂
    by_cases hb : y.natDegree = 0
    · rw [derivative_of_natDegree_zero hb,zero_mul,natDegree_zero] at h₂
      omega
    omega
  by_cases hb : y.natDegree = 0
  · rw [derivative_of_natDegree_zero hb,zero_mul,natDegree_zero] at h₂
    omega
  omega

end BeyondBox.Osculation
