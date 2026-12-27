module

public import BeyondBox.GranvilleCount.Local

/-!
# The weighted Möbius transform on divisor pairs
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped ArithmeticFunction.Moebius

/-- Positive-index real powers as an arithmetic function. -/
def powerFn (w : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun m ↦ if m = 0 then 0 else (m:ℝ)^w, by simp⟩

theorem powerFn_apply (w : ℝ) (m : ℕ) :
    powerFn w m = if m = 0 then 0 else (m:ℝ)^w := rfl

theorem powerFn_mul (w : ℝ) : IsMultiplicative (powerFn w) := by
  refine ⟨by simp [powerFn_apply], fun {m n} _ ↦ ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  simp only [powerFn_apply, hm, hn, mul_ne_zero hm hn, ite_false, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- Real-order Jordan totient, by convolution. -/
def jordan (w : ℝ) : ArithmeticFunction ℝ := powerFn w * (μ : ArithmeticFunction ℝ)

theorem jordan_mul (w : ℝ) : IsMultiplicative (jordan w) :=
  (powerFn_mul w).mul isMultiplicative_moebius.intCast

theorem jordan_prime_succ (w : ℝ) {p : ℕ} (hp : p.Prime) (h : ℕ) :
    jordan w (p^(h+1)) = ((p:ℝ)^w)^(h+1) - ((p:ℝ)^w)^h := by
  rw [jordan, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun d k ↦ powerFn w d * (μ : ArithmeticFunction ℝ) k),
    Nat.sum_divisors_prime_pow hp]
  rw [← sum_filter_of_ne (p := fun i ↦ i ≤ 1) (by
    intro i _ hi
    by_contra hn
    have hi' : i ≠ 0 := by omega
    have hi'' : i ≠ 1 := by omega
    simp [intCoe_apply, moebius_apply_prime_pow hp hi', hi''] at hi)]
  have he : (range (h + 1 + 1)).filter (fun i ↦ i ≤ 1) = {0, 1} := by
    ext i
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    omega
  have hd : p^(h+1) / p = p^h := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  have hp0 : 0 ≤ (p:ℝ) := by positivity
  rw [he, sum_insert (by simp), sum_singleton]
  simp only [pow_zero, Nat.div_one, pow_one, intCoe_apply, moebius_apply_one,
    moebius_apply_prime hp, Int.cast_one, Int.cast_neg, hd, powerFn_apply,
    pow_ne_zero _ hp.ne_zero, ite_false, Nat.cast_pow, ← Real.rpow_natCast_mul hp0,
    mul_comm (↑(h+1:ℕ) : ℝ) w, mul_comm (↑h : ℝ) w, Real.rpow_mul_natCast hp0]
  ring

def coefficient (w : ℝ) (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  normalized A n * jordan w n

theorem coefficient_mul {w : ℝ} {A : ℕ → ℕ → ℝ} {m n : ℕ} (hc : Nat.Coprime m n) :
    coefficient w A (m*n) = coefficient w A m * coefficient w A n := by
  rw [coefficient, normalized_mul hc, (jordan_mul w).map_mul_of_coprime hc,
    coefficient, coefficient]
  ring

theorem coefficient_one (w : ℝ) (A : ℕ → ℕ → ℝ) : coefficient w A 1 = 1 := by
  rw [coefficient, normalized_one, (jordan_mul w).map_one, mul_one]

/-- Group pairs by their product. Zero coordinates contribute nothing. -/
theorem coefficient_fiber (w : ℝ) (A : ℕ → ℕ → ℝ) (B : ℝ) (n : ℕ) :
    (∑' p : (fun q : ℕ × ℕ ↦ q.1*q.2) ⁻¹' ({n} : Set ℕ), term w (law A B) p) =
      B * coefficient w A n := by
  rw [_root_.tsum_subtype]
  rw [tsum_eq_sum (s := n.divisorsAntidiagonal) (by
    intro p hp
    by_cases he : p.1*p.2 = n
    · have hn : n = 0 := by_contra fun hn ↦ hp (Nat.mem_divisorsAntidiagonal.mpr ⟨he, hn⟩)
      simp [Set.indicator, term, law, he, hn]
    · simp [Set.indicator, he])]
  rw [coefficient, jordan, ArithmeticFunction.mul_apply, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  have h₁ := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, he, ite_true,
    term, law, powerFn_apply, h₁, ite_false, intCoe_apply]
  ring

end BeyondBox.GranvilleCount
