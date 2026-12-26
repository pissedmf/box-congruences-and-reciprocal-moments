module

public import BeyondBox.Generic.Uniform

/-!
# The lowest term of the differentiated equation

A coefficient derivation preserves order. Differentiation in the
path variable lowers positive order by exactly one in characteristic zero.
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Generic BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Osculation

variable {R F : Type*} [CommRing R] [Field F] {e n : ℕ}

theorem vary_dvd (D : Derivation ℤ F F) {f : F[X]} (h : X ^ n ∣ f) :
    X ^ n ∣ vary D f := by
  rw [X_pow_dvd_iff] at h ⊢
  intro j hj
  rw [coeff_vary,h j hj,map_zero]

theorem diff_dvd {f : F[X]} (h : X ^ (n+1) ∣ f) : X ^ n ∣ derivative f := by
  rw [X_pow_dvd_iff] at h ⊢
  intro j hj
  rw [coeff_derivative,h _ (by omega),zero_mul]

theorem transverse [CharZero F] (D : Derivation ℤ F F) (f a : F[X]) (h : X ∣ f)
    (ha : D (a.eval 0) ≠ 0)
    (he : derivative f * vary D a = vary D f * derivative a) : f = 0 := by
  by_contra hn
  have hx : ¬ X ∣ vary D a := by
    rwa [X_dvd_iff,coeff_zero_eq_eval_zero,vary_at_zero]
  have go (k : ℕ) : X ^ k ∣ f := by
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simpa using h
      | succ k =>
        have h₁ : X ^ (k+1) ∣ derivative f :=
          prime_X.pow_dvd_of_dvd_mul_right _ hx (he.symm ▸
            dvd_mul_of_dvd_left (vary_dvd D ih) (derivative a))
        rw [X_pow_dvd_iff] at h₁ ih ⊢
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
        · exact ih i hl
        have hv := h₁ k (by omega)
        rw [coeff_derivative] at hv
        exact (mul_eq_zero.mp hv).resolve_right (by exact_mod_cast (Nat.succ_ne_zero k))
  have h₁ := natDegree_le_of_dvd (go (f.natDegree+1)) hn
  rw [natDegree_X_pow] at h₁
  omega

end BeyondBox.Osculation
