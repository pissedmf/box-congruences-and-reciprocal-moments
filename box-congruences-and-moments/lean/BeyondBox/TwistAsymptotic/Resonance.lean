module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

/-!
# Excluding short resonances above the determinant transition
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- Integral cubic factor in the quartic. -/
def binary (A B x y : ℤ) : ℤ := x ^ 3 + A * x * y ^ 2 + B * y ^ 3

theorem cubic_congruence {A B x y θ q : ℤ}
    (hθ : q ^ 2 ∣ binary A B θ 1) (hxy : q ^ 2 ∣ x - θ * y) :
    q ^ 2 ∣ binary A B x y := by
  have he : binary A B x y = (x - θ * y) *
      (x ^ 2 + θ * x * y + (θ ^ 2 + A) * y ^ 2) + binary A B θ 1 * y ^ 3 := by
    unfold binary
    ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_left hxy _) (dvd_mul_of_dvd_left hθ _)

/-- Monicity forces rational roots to be integral. Only the elementary
denominator argument is required. -/
theorem integral_root {A B x y : ℤ} (hy : 0 < y) (h : binary A B x y = 0) :
    ∃ r : ℤ, binary A B r 1 = 0 ∧ x = r * y := by
  let t := (x : ℚ) / y
  have hd : (t.den : ℤ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have he : x * (t.den : ℤ) = t.num * y := by
    have ht : (x : ℚ) / y = (t.num : ℚ) / t.den := (Rat.num_div_den t).symm
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast hy.ne') (by exact_mod_cast t.den_ne_zero)).mp ht
  have hn : binary A B t.num t.den = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hy.ne')
    rw [mul_zero]
    calc
      _ = (t.den : ℤ) ^ 3 * binary A B x y := by
        unfold binary
        linear_combination -(x ^ 2 * (t.den : ℤ) ^ 2 + x * t.den * t.num * y +
          (t.num ^ 2 + A * (t.den : ℤ) ^ 2) * y ^ 2) * he
      _ = 0 := by rw [h, mul_zero]
  have hc := (Rat.isCoprime_num_den t).symm
  have hdiv : (t.den : ℤ) ∣ t.num ^ 3 := by
    refine ⟨-A * t.num * t.den - B * (t.den : ℤ) ^ 2, ?_⟩
    unfold binary at hn
    linear_combination hn
  have h1 : (t.den : ℤ) ∣ 1 := by
    rw [pow_succ, pow_succ, pow_succ, pow_zero] at hdiv
    exact hc.dvd_of_dvd_mul_right (hc.dvd_of_dvd_mul_right (hc.dvd_of_dvd_mul_right hdiv))
  obtain ⟨v, hv⟩ := h1
  have hx : x = t.num * v * y := by linear_combination x * hv + v * he
  refine ⟨t.num * v, ?_, hx⟩
  rw [hx] at h
  apply mul_left_cancel₀ (pow_ne_zero 3 hy.ne')
  unfold binary at h ⊢
  linear_combination h

/-- For every rational linear factor there is a large complementary
square factor of the modulus whose root differs at every prime. -/
def Balanced (A B θ q : ℤ) (Y : ℤ) : Prop :=
  ∀ r : ℤ, binary A B r 1 = 0 → ∃ b : ℤ, b ^ 2 ∣ q ^ 2 ∧
    IsCoprime (b ^ 2) (r - θ) ∧ Y < b ^ 2

theorem separated_nonzero {A B x y θ q Y : ℤ} (hbal : Balanced A B θ q Y)
    (hxy : q ^ 2 ∣ x - θ * y) (hy : 0 < y) (hsmall : y ≤ Y) :
    binary A B x y ≠ 0 := by
  intro he
  obtain ⟨r, hr, hx⟩ := integral_root hy he
  obtain ⟨b, hb, hc, hlarge⟩ := hbal r hr
  rw [hx, ← sub_mul] at hxy
  have hd := hc.dvd_of_dvd_mul_left (hb.trans hxy)
  exact (not_lt_of_ge (Int.le_of_dvd hy hd)) (lt_of_le_of_lt hsmall hlarge)

theorem binary_bound {A B x y U : ℤ} (hx : |x| ≤ U) (hy : |y| ≤ U) :
    |binary A B x y| ≤ (1 + |A| + |B|) * U ^ 3 := by
  have hu : 0 ≤ U := (abs_nonneg x).trans hx
  calc
    _ ≤ |x ^ 3| + |A * x * y ^ 2| + |B * y ^ 3| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ U ^ 3 + |A| * U * U ^ 2 + |B| * U ^ 3 := by
      simp only [abs_mul, abs_pow]
      gcongr
    _ = _ := by ring

theorem no_short_vector {A B x y θ q U : ℤ}
    (hθ : q ^ 2 ∣ binary A B θ 1) (hbal : Balanced A B θ q U)
    (hxy : q ^ 2 ∣ x - θ * y) (hy : 0 < y) (hx : |x| ≤ U) (hy' : y ≤ U)
    (hsmall : (1 + |A| + |B|) * U ^ 3 < q ^ 2) : False := by
  have hn := separated_nonzero hbal hxy hy hy'
  have hd : q ^ 2 ∣ |binary A B x y| := (dvd_abs _ _).mpr (cubic_congruence hθ hxy)
  have hle := Int.le_of_dvd (abs_pos.mpr hn) hd
  exact (not_lt_of_ge hle) ((binary_bound hx (by rwa [abs_of_pos hy])).trans_lt hsmall)

/-- Small-denominator obstruction for the initial count and the
three elementary sieve tests. Here `y = t*k*j*v²*P`. -/
theorem no_resonance {A B θ θ' q n r r' y U : ℤ} (hθ : q ^ 2 ∣ binary A B θ 1)
    (hbal : Balanced A B θ q U) (hn : q ^ 2 ∣ n ^ 2) (hl : q ^ 2 ∣ θ' - θ)
    (hi : q ^ 2 ∣ r * r' - 1) (hy : 0 < y) (hy' : y ≤ U)
    (hsmall : (1 + |A| + |B|) * U ^ 3 < q ^ 2) (z : ℤ) :
    U < |r * (θ' * y * r' - z * n ^ 2)| := by
  by_contra! h
  refine no_short_vector hθ hbal ?_ hy h hy' hsmall
  rw [show r * (θ' * y * r' - z * n ^ 2) - θ * y =
    (r * r' - 1) * (θ' * y) + (θ' - θ) * y - (r * z) * n ^ 2 by ring]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hi _) (dvd_mul_of_dvd_left hl _))
    (dvd_mul_of_dvd_right hn _)

end BeyondBox.TwistAsymptotic
