module

public import BeyondBox.MultiplierMoment.Arithmetic

/-!
# The normalization and reality of the primitive projection
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment


open ArithmeticFunction

open scoped ComplexConjugate

def energy3 {m : ℕ} (I J L : Finset ℤ) (χ : DirichletCharacter ℂ m) : ℝ :=
  ‖S χ I * S χ J * conj (S χ L)‖ ^ 2

theorem energy3_nonneg {q : ℕ} (I J L : Finset ℤ) (χ : DirichletCharacter ℂ q) :
    0 ≤ energy3 I J L χ := sq_nonneg _

def moment (q : ℕ) (I J L : Finset ℤ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q with χ ≠ 1, energy3 I J L χ

variable {q M N K : ℕ} [NeZero q] {a : ℤ}

theorem primitive_real (ha : IsCoprime a (q : ℤ)) (I J L : Finset ℤ) :
    (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, weight a I J L χ).im = 0 := by
  rw [exact_projection ha, Complex.im_sum]
  exact sum_eq_zero fun f _ => by simp [Complex.mul_im]

theorem normalized_projection (ha : IsCoprime a (q : ℤ)) (hm : 0 < M) (hn : 0 < N)
    (hk : 0 < K) :
    D q M N K * q.totient * P q a M N K =
      ∑ f ∈ q.divisors, (moebius (q / f) : ℝ) * f.totient *
        restricted q f a (initial M) (initial N) (initial K) := by
  have hq := NeZero.pos q
  have hp := Nat.totient_pos.mpr hq
  have hD : D q M N K * q.totient ≠ 0 := by unfold D; positivity
  rw [projected_real ha, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_left_comm, mul_div_cancel₀ _ hD, mul_assoc]

end BeyondBox.MultiplierMoment
