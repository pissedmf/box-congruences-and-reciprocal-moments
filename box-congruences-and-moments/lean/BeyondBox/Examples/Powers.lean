module

public import BeyondBox.Examples.Alignment

/-!
# A lower bound on the divisor mass at the prescribed positions
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

open Hyperbola

namespace Examples

variable {f : ℕ → ℚ} {β : ℝ}

variable {F : Rule}

theorem power_weight (n : ℕ) : weight (2^(n+1)) = 1/2 := by
  rw [weight,Nat.totient_prime_pow_succ Nat.prime_two]
  simp only [show 2-1 = (1:ℕ) by decide,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  field_simp

theorem power_mass (n : ℕ) : g (2^n) = 1+(n:ℝ)/2 := by
  unfold g
  rw [Nat.divisors_prime_pow Nat.prime_two,sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [sum_range_succ,ih,power_weight,Nat.cast_succ]
    ring

theorem high_mass (n : ℕ) (hn : n%2 ≠ 0) :
    ((n:ℝ)+1)/2 ≤ g (sequence alternating n).den := by
  obtain ⟨i,h⟩ := Nat.odd_iff.mpr (show n%2=1 by omega)
  have hi := gmono (sequence alternating n).den_pos (show 2^n ∣ (sequence alternating n).den by
    rw [h]; exact powers i)
  rw [power_mass] at hi
  linarith

theorem jump_odd (hn : n%2 ≠ 0) : Jump alternating n (((n:ℝ)+1)*1) := by
  rw [mul_one,Jump]
  change (if n%2 = 0 then _ else _) = _
  rw [ite_eq_right hn]
  rfl

theorem odd_often : ∃ᶠ n : ℕ in atTop, n%2 ≠ 0 :=
  frequently_atTop.mpr fun n => ⟨2*n+1,by omega,by omega⟩

theorem alternating_jumps : Jumps (sequence alternating) := by
  exact jumps (odd_often.mono fun n hn => ⟨1,one_pos,
    one_le_pow₀ (gone (sequence _ _).den_pos),jump_odd hn⟩)

theorem alternating_large : Large (sequence alternating) := by
  intro K hK
  refine (odd_often.and_eventually (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8*K)))).mono ?_
  rintro n ⟨hn,he⟩
  have hp : 8*K ≤ (n:ℝ) := he
  have hi := (jump_odd hn).lower (by positivity)
  refine (mul_le_mul_of_nonneg_left hi hK.le).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (qpos _ _).le
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (high_mass n hn) 3)
  have hl : 8*K ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  linarith only [mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ n+1)]

end Examples

end Endpoint

end BeyondBox.Pairs
