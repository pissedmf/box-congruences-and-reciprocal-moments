module

public import BeyondBox.TwistFrames.Counts

/-!
# Uniform root multiplicity for the extra square divisor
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

open BeyondBox.TwistRootBounds

def L (A B : ℤ) := 1 + 3 * (disc A B).natAbs ^ 2 * (disc A B).natAbs

theorem L_one (A B : ℤ) : 1 ≤ L A B := Nat.le_add_right _ _

variable (q : P n D.bad) {p d e : ℕ}

theorem number_bound (hd : 4*A^3 + 27*B^2 ≠ 0) (hp : p.Prime) (d : ℕ) :
    D.number q p d ≤ L A B := by
  by_cases h : d=0
  · rw [h,number_zero]
    exact L_one _ _
  exact (card_filter_le ..).trans (prime_power_bound hd hp (Nat.pos_of_ne_zero h))

theorem vanishing (hz : D.number q p d = 0) (e : ℕ) :
    D.number q p (d+e) = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨r,hr⟩ := card_pos.mp h
  have ht := restricted_down (pow_dvd_pow _ (Nat.le_add_right d e)) hr
  exact hz.not_gt (card_pos.mpr ⟨_,ht⟩)

/-- Adding a prime power to a fixed profile costs a bounded factor.
If its original local count vanishes then the new one also vanishes. -/
theorem number_le (hd : 4*A^3 + 27*B^2 ≠ 0) (hp : p.Prime) (d e : ℕ) :
    D.number q p (d+e) ≤ D.number q p d * L A B := by
  by_cases h : D.number q p d = 0
  · rw [D.vanishing q h, h, zero_mul]
  exact (D.number_bound q hd hp _).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h))

theorem factor_zero {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hn : p ∉ d.primeFactors) :
    d.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun h => hn (Nat.mem_primeFactors.mpr ⟨hp,h,hd.ne'⟩)

theorem fill_factors {M : Type*} [CommMonoid M] {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ∣ v) (w : ℕ → ℕ → M) (hw : ∀ p, w p 0 = 1) :
    (∏ p ∈ u.primeFactors, w p (u.factorization p)) =
    ∏ p ∈ v.primeFactors, w p (u.factorization p) := by
  apply prod_subset
  · intro p h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact Nat.mem_primeFactors.mpr ⟨hp,hd.trans huv,hv.ne'⟩
  · intro p hp hn
    rw [factor_zero hu (Nat.mem_primeFactors.mp hp).1 hn,hw]

theorem added_product {M : Type*} [CommMonoid M] {u v : ℕ} (hv : 0 < v)
    (huv : u ∣ v) (w : ℕ → M) :
    (∏ p ∈ u.primeFactors, w p) =
    ∏ p ∈ v.primeFactors, if p ∈ u.primeFactors then w p else 1 := by
  have hs : v.primeFactors ∩ u.primeFactors = u.primeFactors := by
    apply inter_eq_right.mpr
    intro p h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact Nat.mem_primeFactors.mpr ⟨hp,hd.trans huv,hv.ne'⟩
  rw [prod_ite_mem,hs]

theorem lift_upper (hd : 4*A^3 + 27*B^2 ≠ 0) {k : ℕ} (hk : 0 < k) :
    (D.lift q k).card ≤ (D.lift q 1).card * ∏ _ ∈ k.primeFactors, L A B := by
  have hm := m_pos q
  have hv := Nat.mul_pos hm hk
  rw [D.card_lift q k hk,D.card_lift q 1 one_pos,mul_one,
    fill_factors hm hv (dvd_mul_right ..) (D.number q) (D.number_zero q),
    added_product hv (dvd_mul_left ..) (fun _ => L A B),← prod_mul_distrib]
  apply prod_le_prod
  intro p hp
  have hpp := (Nat.mem_primeFactors.mp hp).1
  rw [Nat.factorization_mul hm.ne' hk.ne',add_apply]
  split
  · exact D.number_le q hd hpp _ _
  · rename_i hn
    rw [factor_zero hk hpp hn, add_zero,mul_one]

theorem lift_subpower (hd : 4*A^3 + 27*B^2 ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : P n D.bad) (k : ℕ), 0 < k →
      ((D.lift q k).card:ℝ) ≤ C * b D.r (R A B) q * m q * (k:ℝ)^ε := by
  obtain ⟨C,hc,h⟩ := subpower (show 1 ≤ (L A B:ℝ) by exact_mod_cast L_one A B) he
  refine ⟨C,hc,fun q k hk => ?_⟩
  have hm := m_pos q
  rw [D.b_eq]
  have hl : ((D.lift q k).card:ℝ) ≤
      (D.lift q 1).card * ∏ _ ∈ k.primeFactors, (L A B:ℝ) := by
    exact_mod_cast D.lift_upper q hd hk
  refine (hl.trans (mul_le_mul_of_nonneg_left (h _ hk) (Nat.cast_nonneg _))).trans_eq ?_
  field_simp

end Colors

end BeyondBox.TwistFrames
