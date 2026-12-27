module

public import BeyondBox.CrossPrime.Lifts
public import BeyondBox.CrossPrime.Progression

/-!
# Elementary local tests for the crossing sieve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossPrime

open CrossBase

variable {A B : ℤ} {p P : ℕ} {s : Scale} {K : ℝ} {z : Triple}

theorem large (hk : 1 ≤ K) (ht : 4*K ≤ s.t) (hp : s.t^20 < (p:ℝ))
    (hg : Good A B P s z) (T : Finset Row)
    (hT : ∀ x ∈ T, Test K s P z.j z.θ 1 1 z.q x ∧ p ∣ x.2) :
    (T.card:ℝ) ≤ s.W/s.t^14 := by
  have ht' := zero_lt_one.trans_le s.start
  have hw := (pow_pos ht' _).trans_le s.w
  have hk' : 8*K ≤ s.t^6 := calc
    _ ≤ s.t^2 := by nlinarith
    _ ≤ s.t^6 := pow_le_pow_right₀ s.start (by decide)
  refine (progression hk (pow_pos ht' 20) hp.le hg T hT).trans ?_
  apply (div_le_div_iff₀ (pow_pos ht' 20) (pow_pos ht' 14)).mpr
  rw [show 20 = 6+14 by decide,pow_add,← mul_assoc s.W,mul_comm s.W]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' hw.le) (by positivity)

end BeyondBox.CrossPrime
