module

public import BeyondBox.TwistDirections.Sieve
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.FieldSimp

/-!
# Primitive density for a cyclic projective lattice
-/

@[expose] public section

noncomputable section

open Finset Filter ArithmeticFunction BeyondBox.TwistDirections
open scoped Classical

namespace BeyondBox.TwistPlanar

/-- Coprime arguments split the correction to the lattice index. -/
theorem gcd_product {a b : ℕ} (hc : a.Coprime b) (m : ℕ) :
    Nat.gcd m (a*b) = Nat.gcd m a * Nat.gcd m b := by
  let x := Nat.gcd m (a*b)
  have hx : x ∣ m := Nat.gcd_dvd_left _ _
  have he := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (x := x) hc).mpr
    (Nat.gcd_dvd_right _ _)
  apply Nat.dvd_antisymm
  · change x ∣ _
    rw [← he]
    exact Nat.mul_dvd_mul
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hx) (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hx) (Nat.gcd_dvd_right _ _))
  exact Nat.dvd_gcd ((hc.gcd_both m m).mul_dvd_of_dvd_of_dvd
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))

/-- Index multiplier contributed by the content sieve. -/
def term (u e : ℕ) := mob e * (Nat.gcd (u^2) e : ℝ) / (e : ℝ)^2

theorem term_abs {u : ℕ} (hu : 0 < u) (e : ℕ) :
    |term u e| ≤ (u : ℝ)^2 * (1 / (e : ℝ)^2) := by
  have h : (Nat.gcd (u^2) e : ℝ) ≤ (u : ℝ)^2 := by
    exact_mod_cast Nat.le_of_dvd (show 0 < u^2 by positivity) (Nat.gcd_dvd_left _ e)
  rw [term, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (e:ℝ)), abs_of_nonneg
    (Nat.cast_nonneg (Nat.gcd (u^2) e) : (0:ℝ) ≤ _), ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (Nat.cast_nonneg _) (abs_mob_le e)).trans h) (sq_nonneg _)

theorem term_summable {u : ℕ} (hu : 0 < u) : Summable (term u) := by
  apply Summable.of_norm_bounded
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left ((u : ℝ)^2))
  intro e
  rw [Real.norm_eq_abs]
  exact term_abs hu e

private theorem term_mul (u : ℕ) {e f : ℕ} (hc : e.Coprime f) :
    term u (e*f) = term u e * term u f := by
  simp only [term, mob, gcd_product hc, isMultiplicative_moebius.map_mul_of_coprime hc,
    Int.cast_mul, Nat.cast_mul, mul_pow]
  ring

def localTerm (u p : ℕ) :=
  if p.Prime then 1 - (Nat.gcd (u^2) p : ℝ)/(p : ℝ)^2 else 1

private theorem term_local (u : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑' h : ℕ, term u (p^h) = localTerm u p := by
  rw [tsum_eq_sum (s := {0,1}) (by
    intro h hh
    simp only [mem_insert, mem_singleton, not_or] at hh
    simp [term, mob, moebius_apply_prime_pow hp hh.1, hh.2]),
    sum_insert (by decide), sum_singleton]
  simp [term, mob, localTerm, hp, moebius_apply_prime hp, sub_eq_add_neg, neg_div]

theorem term_prod {u : ℕ} (hu : 0 < u) :
    HasProd (localTerm u) (∑' e, term u e) := by
  have hh := EulerProduct.eulerProduct_hasProd
    (show term u 1 = 1 by simp [term, mob])
    (fun {_ _} hc => term_mul u hc) (term_summable hu).norm
    (show term u 0 = 0 by simp [term])
  have hs : Function.mulSupport (localTerm u) ⊆ {p : ℕ | p.Prime} := by
    intro p hp
    by_contra hn
    exact hp (by simp [localTerm, show ¬ p.Prime from hn])
  apply (hasProd_subtype_iff_of_mulSupport_subset hs).mp
  exact hh.congr_fun fun p => (term_local u p.property).symm

def baseFactor (p : ℕ) := if p.Prime then 1 - 1/(p : ℝ)^2 else 1

def zetaInv := ∏' p, baseFactor p

theorem base_prod : HasProd baseFactor zetaInv := by
  have h : baseFactor = localTerm 1 := by ext; simp [baseFactor, localTerm]
  rw [zetaInv, h]
  exact (term_prod (by decide : 0 < 1)).multipliable.hasProd

/-- Content inversion gives the Euler density even at primes of the modulus. -/
theorem density_formula {u : ℕ} (hu : 0 < u) :
    (∑' e, term u e) = zetaInv * ∏ p ∈ u.primeFactors, (1 + 1/(p:ℝ))⁻¹ := by
  let f (p : ℕ) := if p ∈ u.primeFactors then (1 + 1/(p:ℝ))⁻¹ else 1
  have hp : HasProd f (∏ p ∈ u.primeFactors, (1 + 1/(p:ℝ))⁻¹) := by
    have hs : (∏ p ∈ u.primeFactors, f p) =
        ∏ p ∈ u.primeFactors, (1 + 1/(p:ℝ))⁻¹ :=
      prod_congr rfl fun p hp => by simp only [f, ite_eq_left hp]
    rw [← hs]
    exact hasProd_prod_of_ne_finset_one fun p hp => by simp only [f, ite_eq_right hp]
  apply (term_prod hu).unique
  refine (base_prod.mul hp).congr_fun ?_
  intro p
  by_cases h : p.Prime
  · by_cases hd : p ∣ u
    · have hg : Nat.gcd (u^2) p = p :=
        Nat.gcd_eq_right (dvd_pow hd (by decide : 2 ≠ 0))
      have hm : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨h, hd, hu.ne'⟩
      have hpos : 0 < (p:ℝ) := by exact_mod_cast h.pos
      simp only [baseFactor, localTerm, h, ite_true, f, hm, hg]
      field_simp
      ring
    have hc : (u^2).Coprime p := (h.coprime_iff_not_dvd.mpr hd).symm.pow_left _
    simp [baseFactor, localTerm, h, hc.gcd_eq_one, f, Nat.mem_primeFactors, hd]
  simp [baseFactor, localTerm, h, f, Nat.mem_primeFactors]

end BeyondBox.TwistPlanar
