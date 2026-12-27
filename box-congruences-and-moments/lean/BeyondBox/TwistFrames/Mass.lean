module

public import BeyondBox.TwistFrames.Uniform
public import BeyondBox.TwistFrames.Zeta

/-!
# Adding squarefree primes to the projective density
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

open BeyondBox.TwistEuler

variable {n : ℕ} {A B : ℤ} {J : Finset (Fin (n+1))} (D : Colors A B J)

namespace Colors

variable (q : P n D.bad) {k p h : ℕ}

/-- The local primitive mass after removing the unrestricted primitive factor. -/
def atom (p h : ℕ) : ℝ :=
  if h = 0 then 1 else
    (D.number q p h : ℝ) / ((p:ℝ)^h)^2 * (1 + 1/(p:ℝ))⁻¹

@[simp] theorem atom_zero (p : ℕ) : D.atom q p 0 = 1 := by simp [atom]

def weighted (k : ℕ) : ℝ := (D.lift q k).card * rootCore z (m q) k

def ratio (p : ℕ) :=
  if p.Prime then D.atom q p ((m q).factorization p + 1) /
    D.atom q p ((m q).factorization p) else 0

theorem weighted_product (hk : 0 < k) :
    D.weighted q k = (m q:ℝ) * z * ∏ p ∈ (m q*k).primeFactors,
      D.atom q p ((m q*k).factorization p) := by
  have he : ∏ p ∈ (m q*k).primeFactors, ((p:ℝ)^((m q*k).factorization p))^2 =
      ((m q:ℝ)*k)^2 := by
    rw [prod_pow]
    exact_mod_cast congrArg (fun x : ℕ => x^2)
      (Nat.prod_primeFactors_pow_factorization (Nat.mul_pos (m_pos q) hk).ne').symm
  have h (p) (hp : p ∈ (m q*k).primeFactors) :
      D.atom q p ((m q*k).factorization p) =
      (D.number q p ((m q*k).factorization p):ℝ) /
        ((p:ℝ)^((m q*k).factorization p))^2 * (1+1/(p:ℝ))⁻¹ := by
    obtain ⟨h1,h2,h3⟩ := Nat.mem_primeFactors.mp hp
    exact ite_eq_right (h1.factorization_pos_of_dvd h3 h2).ne'
  rw [prod_congr rfl h, prod_mul_distrib,prod_div_distrib,he,weighted,D.card_lift q k hk,
    Nat.cast_prod,rootCore]
  ring

theorem atom_nonneg (p h : ℕ) : 0 ≤ D.atom q p h := by
  unfold atom
  split <;> positivity

theorem weighted_nonneg (k : ℕ) : 0 ≤ D.weighted q k := by
  have hz := z_range.1
  unfold weighted rootCore
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
    (prod_nonneg fun _ _ => by positivity))

theorem ratio_nonneg (p : ℕ) : 0 ≤ D.ratio q p := by
  unfold ratio
  split
  · exact div_nonneg (D.atom_nonneg ..) (D.atom_nonneg ..)
  · exact le_rfl

theorem atom_next (hp : p.Prime) :
    D.atom q p ((m q).factorization p + 1) =
      D.atom q p ((m q).factorization p) * D.ratio q p := by
  rw [ratio,ite_eq_left hp]
  let d := (m q).factorization p
  have hp0 := hp.pos
  by_cases h : D.number q p d = 0
  · have hz : D.atom q p (d+1) = 0 := by simp [atom,D.vanishing q h 1]
    change D.atom q p (d+1) = D.atom q p d * (D.atom q p (d+1)/D.atom q p d)
    rw [hz,zero_div,mul_zero]
  · have h0 : 0 < D.atom q p d := by
      unfold atom
      split <;> positivity
    rw [mul_comm,div_mul_cancel₀ _ h0.ne']

theorem weighted_base :
    D.weighted q 1 = (m q:ℝ) * z * ∏ p ∈ (m q).primeFactors,
      D.atom q p ((m q).factorization p) := by
  rw [D.weighted_product q one_pos,mul_one]

theorem weighted_lift (hk : Squarefree k) :
    D.weighted q k = D.weighted q 1 * ArithmeticFunction.prodPrimeFactors (D.ratio q) k := by
  have hp := Nat.pos_of_ne_zero hk.ne_zero
  have hm := m_pos q
  have hv := Nat.mul_pos hm hp
  rw [D.weighted_product q hp,D.weighted_base,ArithmeticFunction.prodPrimeFactors_apply hk.ne_zero,
    fill_factors hm hv (dvd_mul_right ..) (D.atom q) (D.atom_zero q),
    added_product hv (dvd_mul_left ..) (D.ratio q),mul_assoc ((m q:ℝ)*z),← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro p h
  have hpp := (Nat.mem_primeFactors.mp h).1
  rw [Nat.factorization_mul hm.ne' hp.ne',add_apply]
  split
  · rename_i hh
    rw [Nat.factorization_eq_one_of_squarefree hk hpp (Nat.mem_primeFactors.mp hh).2.1,
      D.atom_next q hpp]
  · rename_i hh
    rw [factor_zero hp hpp hh,add_zero,mul_one]

end Colors

end BeyondBox.TwistFrames
