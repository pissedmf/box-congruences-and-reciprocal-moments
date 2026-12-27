module

public import BeyondBox.FieldParameters.Residue

/-!
# A single modulus for both valuation tests and the correction
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open MeasureTheory

/-- At least two digits for each exceptional prime. We may always
increase a fixed bad modulus. -/
def Adequate (b : ℕ) : Prop :=
  ∀ p : Nat.Primes, p.val ∣ b → 2 ≤ b.factorization p.val

theorem adequate_square {b : ℕ} (hb : 0 < b) : Adequate (b^2) := by
  intro p hp
  have h := p.property.factorization_pos_of_dvd hb.ne' (p.property.dvd_of_dvd_pow hp)
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  omega

namespace Modulus
variable {b k d : ℕ}

def sieve (b k d : ℕ) : Modulus :=
  ofNat (max b 1 * (max k 1) ^ 3 * (max d 1) ^ 2) (by positivity)

theorem sieve_q (hb : 0 < b) (hk : 0 < k) (hd : 0 < d) :
    (sieve b k d).q = b * k ^ 3 * d ^ 2 := by
  change max b 1 * max k 1 ^ 3 * max d 1 ^ 2 = _
  rw [max_eq_left hb, max_eq_left hk, max_eq_left hd]

theorem selected (hb : 0 < b) (ha : Adequate b) (hk : 0 < k) (hd : 0 < d)
    (p : Nat.Primes) (hp : p.val ∣ b*k) :
    k.factorization p.val + overhead b p ≤ (sieve b k d).q.factorization p.val := by
  obtain ⟨_, hg, hw⟩ := precision hb hk hd p.val
  rw [sieve_q hb hk hd]
  by_cases he : p.val ∣ k
  · have h := hg p.property he
    unfold overhead
    omega
  · have h := ha p ((p.property.dvd_mul.mp hp).resolve_right he)
    rw [overhead, max_eq_right h]
    exact hw

theorem auxiliary (hb : 0 < b) (hk : 0 < k) (hd : 0 < d)
    (p : Nat.Primes) (hp : p.val ∣ d) :
    2 ≤ (sieve b k d).q.factorization p.val := by
  rw [sieve_q hb hk hd]
  have h := p.property.factorization_pos_of_dvd hd.ne' hp
  exact le_trans (by omega) (precision hb hk hd p.val).1

theorem depth_pos {Z : Modulus} (p : Z.U) : 0 < Z.q.factorization p.val.val :=
  p.val.property.factorization_pos_of_dvd Z.pos.ne' ((Z.support p.val).mp p.property)

end Modulus

variable {Y : Nat.Primes → Type*} [∀ p, MeasurableSpace (Y p)] {μ : ∀ p, Measure (Y p)}
    {m b : ℕ} {C : ℝ}

def predicates (A : ∀ p, Residue (μ p) p m b C) (k d : ℕ) :
    Predicates (Modulus.sieve b k d) where
  primitive := fun p ↦ unitDigit p.val
  exactAt := fun p ↦ (A p.val).exactAt (k.factorization p.val.val)
  deep := fun p ↦ (A p.val).deep
  charge := fun p ↦ (A p.val).charge (k.factorization p.val.val)
  pos := fun p _ ↦ (A p.val).charge_pos _ _

end BeyondBox.FieldParameters
