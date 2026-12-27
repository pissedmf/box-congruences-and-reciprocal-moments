module

public import BeyondBox.SquareSieve.Sieve
public import BeyondBox.SquareAlgebra.Residues
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import BeyondBox.SquareTail.Extra
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.RingTheory.Int.Basic

/-!
# A fixed class and exact squarefree extraction
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron SquareAlgebra

def seedSign (a : ℕ) : ℤ := if a = 1 then -1 else 1

def seed (P a : ℕ) : Triple :=
  (seedSign a, seedSign a, seedSign a ^ 3 * 102913 ^ P.factorial)

def fixed (P a : ℕ) (x : Triple) : Prop :=
  residue P.factorial x = residue P.factorial (seed P a)

theorem seedSign_nonzero (a p : ℕ) [Fact p.Prime] : (seedSign a : ZMod p) ≠ 0 := by
  unfold seedSign
  split <;> simp

theorem seedSign_mod {a : ℕ} (ha : a = 1 ∨ a = 3) : seedSign a ≡ -(a : ℤ) [ZMOD 4] := by
  rcases ha with rfl | rfl <;> decide

private theorem first_special {p : ℕ} : R (1 : ZMod p) 1 1 = 102913 := by
  have h : R (1 : ℤ) 1 1 = 102913 := by decide
  simpa only [cast_R, Int.cast_one, Int.cast_ofNat] using congrArg (Int.cast (R := ZMod p)) h

private theorem second_special {p : ℕ} : R (1 : ZMod p) 1 0 = 33472 := by
  have h : R (1 : ℤ) 1 0 = 33472 := by decide
  simpa only [cast_R, Int.cast_one, Int.cast_zero, Int.cast_ofNat] using
    congrArg (Int.cast (R := ZMod p)) h

/-- The exponent P! maps 102913 to 1 at every fixed prime except
its own divisors. At a divisor, the zero input gives a unit. -/
theorem seed_special {P p : ℕ} [Fact p.Prime] (hp : p ≤ P) :
    R (1 : ZMod p) 1 (102913 ^ P.factorial) ≠ 0 := by
  by_cases h : (102913 : ZMod p) = 0
  · rw [h, zero_pow (Nat.factorial_pos _).ne', second_special]
    rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff] at h
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    intro h'
    have hc : Nat.Coprime 102913 33472 := by decide
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, Fact.out, h, h'⟩) hc
  · have hp' := (Fact.out : p.Prime).two_le
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (show 0 < p - 1 by omega) (show p - 1 ≤ P by omega)
    rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one h, one_pow, first_special]
    exact h

theorem fixed_units {P p a : ℕ} {x : Triple} (hx : fixed P a x)
    (hp : p.Prime) (hle : p ≤ P) :
    ¬ (p : ℤ) ∣ x.1 ∧ ¬ (p : ℤ) ∣ R x.1 x.2.1 x.2.2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : (p : ℤ) ∣ P.factorial := by exact_mod_cast hp.dvd_factorial.mpr hle
  simp only [fixed, seed, residue, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff] at hx
  have h1 := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hx.1.of_dvd hd)
  have h2 := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hx.2.1.of_dvd hd)
  have h3 := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hx.2.2.of_dvd hd)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    cast_R, h1, h2, h3, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat]
  have hs := seedSign_nonzero a p
  refine ⟨hs, ?_⟩
  have ht := R_weight (seedSign a : ZMod p) 1 1 (102913 ^ P.factorial)
  rw [mul_one] at ht
  rw [ht]
  exact mul_ne_zero (pow_ne_zero _ hs) (seed_special hle)

theorem fixed_congr {P a : ℕ} {x : Triple} (hx : fixed P a x)
    (ha : a = 1 ∨ a = 3) (hP : 200 ≤ P) :
    x.2.1 ≡ x.1 [ZMOD 12] ∧ x.2.2 ≡ x.1 ^ 3 [ZMOD 12] ∧
    x.1 ≡ -(a : ℤ) [ZMOD 4] := by
  have hd : (12 : ℤ) ∣ P.factorial := by
    exact_mod_cast Nat.dvd_factorial (by decide : 0 < 12) (by omega : 12 ≤ P)
  simp only [fixed, seed, residue, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff] at hx
  have h1 := hx.1.of_dvd hd
  have h2 := hx.2.1.of_dvd hd
  have h3 := hx.2.2.of_dvd hd
  have hpow : (102913 : ℤ) ^ P.factorial ≡ 1 [ZMOD 12] := by
    simpa using (show (102913 : ℤ) ≡ 1 [ZMOD 12] by decide).pow P.factorial
  refine ⟨h2.trans h1.symm, h3.trans ?_,
    (h1.of_dvd (by decide : (4 : ℤ) ∣ 12)).trans (seedSign_mod ha)⟩
  simpa only [mul_one] using (h1.symm.pow 3).mul hpow

theorem base_coprime {P p : ℕ} (hp : p.Prime) (h : P < p) :
    P.factorial.Coprime (p ^ 2) :=
  (hp.coprime_factorial_of_lt h).symm.pow_right 2

end BeyondBox.SquareSieve

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron SquareAlgebra SquareTail

def Clean (q : ℕ) (x : Triple) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ extra p q x

theorem clean_of_fixed {P a q : ℕ} {x : Triple} (hx : fixed P a x)
    (h : ∀ p : ℕ, p.Prime → P < p → ¬ extra p q x) : Clean q x := by
  intro p hp
  rcases lt_or_ge P p with hP | hP
  · exact h p hp hP
  · obtain ⟨hd, hr⟩ := fixed_units hx hp hP
    rintro (⟨_, h3⟩ | ⟨_, h2 | h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hr ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans h3)
    · exact hr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h2)
    · exact hd ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h2)
    · exact hr h1
    · exact hd h1

variable {q n : ℕ} {x : Triple}

theorem Clean.primitive (h : Clean q x) : IsCoprime x.1 x.2.1 := by
  rw [Int.isCoprime_iff_nat_coprime]
  refine Nat.coprime_of_dvd fun p hp hd hu => h p hp (.inr (.inr (.inr ?_)))
  exact ⟨Int.natCast_dvd.mpr hd, Int.natCast_dvd.mpr hu⟩

theorem Clean.branch (h : Clean q x) {p : ℕ} (hp : p.Prime)
    (hr : (p : ℤ) ∣ R x.1 x.2.1 x.2.2) : ¬ (p : ℤ) ∣ x.1 * J x.1 x.2.1 :=
  fun hj => h p hp (.inr (.inr (.inl ⟨hr, hj⟩)))

theorem Clean.coprime (h : Clean q x)
    (he : -R x.1 x.2.1 x.2.2 = (n : ℤ) * (q : ℤ) ^ 2) : n.Coprime q := by
  refine Nat.coprime_of_dvd fun p hp hn hq => h p hp (.inl ⟨hq, ?_⟩)
  rw [← dvd_neg, he, show (p : ℤ) ^ 3 = p * (p : ℤ) ^ 2 by ring]
  exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hn)
    (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hq) _)

theorem Clean.squarefree (h : Clean q x)
    (he : -R x.1 x.2.1 x.2.2 = (n : ℤ) * (q : ℤ) ^ 2) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hp2
  have hn := dvd_trans (dvd_mul_right p p) hp2
  have hq : ¬ p ∣ q := fun hd => (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p, hp, hn, hd⟩) (h.coprime he)
  apply h p hp
  refine .inr (.inl ⟨hq, .inl ?_⟩)
  rw [← dvd_neg, he]
  exact dvd_mul_of_dvd_left (by rw [sq, ← Nat.cast_mul]; exact Int.natCast_dvd_natCast.mpr hp2) _

theorem Clean.d_squarefree (h : Clean q x)
    (hR : (q : ℤ) ^ 2 ∣ R x.1 x.2.1 x.2.2) : Squarefree x.1.natAbs := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hp2
  have hd : (p : ℤ) ^ 2 ∣ x.1 := by
    rw [sq, ← Nat.cast_mul]
    exact Int.natCast_dvd.mpr hp2
  by_cases hq : p ∣ q
  · have hr := (Int.natCast_dvd_natCast.mpr hq).trans
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hR)
    exact h.branch hp hr (dvd_mul_of_dvd_left
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd) _)
  · exact h p hp (.inr (.inl ⟨hq, .inr hd⟩))

/-- The square factor is determined by the branch value alone. -/
theorem square_unique {m r : ℕ} (hn : Squarefree n) (hm : Squarefree m)
    (hq : q ≠ 0) (hr : r ≠ 0) (he : n * q ^ 2 = m * r ^ 2) : q = r := by
  apply Nat.eq_of_factorization_eq hq hr
  intro p
  have hf := congrArg (fun t : ℕ => t.factorization p) he
  simp only [Nat.factorization_mul hn.ne_zero (pow_ne_zero 2 hq),
    Nat.factorization_mul hm.ne_zero (pow_ne_zero 2 hr), Nat.factorization_pow,
    add_apply, smul_apply, smul_eq_mul] at hf
  have hn' := hn.natFactorization_le_one p
  have hm' := hm.natFactorization_le_one p
  omega

def remainder (q : ℕ) (x : Triple) : ℕ :=
  (-R x.1 x.2.1 x.2.2).toNat / q ^ 2

theorem remainder_eq (hr : 0 < -R x.1 x.2.1 x.2.2)
    (hd : (q : ℤ) ^ 2 ∣ R x.1 x.2.1 x.2.2) :
    -R x.1 x.2.1 x.2.2 = (remainder q x : ℤ) * (q : ℤ) ^ 2 := by
  let z := -R x.1 x.2.1 x.2.2
  have he : ↑z.toNat = z := Int.toNat_of_nonneg hr.le
  have hd' : q ^ 2 ∣ z.toNat := by
    apply Int.natCast_dvd_natCast.mp
    rw [he, Nat.cast_pow]
    exact dvd_neg.mpr hd
  have hn : z.toNat = (z.toNat / q ^ 2) * (q ^ 2) := (Nat.div_mul_cancel hd').symm
  have he' : z = ↑(z.toNat / q ^ 2) * (q : ℤ) ^ 2 := by
    convert congrArg (Nat.cast : ℕ → ℤ) hn using 1
    · exact he.symm
    · rw [Nat.cast_mul, Nat.cast_pow]
  exact he'

end BeyondBox.SquareSieve
