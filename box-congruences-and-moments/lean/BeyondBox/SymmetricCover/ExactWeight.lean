module

public import BeyondBox.SymmetricCover.PadicLaw
public import BeyondBox.SymmetricCover.Primitive
public import BeyondBox.SymmetricCover.Table
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The local weight with actual valuation exponents and branch exclusion
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped ENNReal

variable {R : Type*} [CommRing R] {p u v c : R} {k j l : ℕ}

theorem Level.mul (hu : Level p u k) (hv : Level p v j) (hp : Prime p) :
    Level p (u * v) (k + j) := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  exact ⟨a * b, fun e => (hp.dvd_or_dvd e).elim ha hb, by rw [pow_add]; ring⟩

theorem Level.pow (hu : Level p u k) (hp : Prime p) (n : ℕ) :
    Level p (u ^ n) (n * k) := by
  induction n with
  | zero => simpa only [pow_zero, zero_mul, level_zero] using hp.not_dvd_one
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hu hp

theorem exponent_bound (L : CubicTheory p) (hp : Prime p) (ha : Level p u k)
    (hd : Level p (resolvent u v) j) (hl : l ≤ j) :
    2 * L.exponent (specialized u v) + l ≤ 4 * k + 3 * j := by
  have e : Level p (specialized u v).disc (2 * k + j) := by
    rw [local_discriminant]
    exact (ha.pow hp 2).mul hd hp
  obtain ⟨i, hi⟩ := L.index _ _ e
  omega

variable [IsDomain R]

theorem Level.unique (hp : Prime p) (h : Level p u k) (h' : Level p u j) : k = j := by
  obtain ⟨hk, hk'⟩ := (level_iff hp).mp h
  obtain ⟨hj, hj'⟩ := (level_iff hp).mp h'
  rcases lt_trichotomy k j with h | h | h
  · exact (hk' (dvd_trans (pow_dvd_pow _ h) hj)).elim
  · exact h
  · exact (hj' (dvd_trans (pow_dvd_pow _ h) hk)).elim

theorem Level.ne_zero (hp : Prime p) (h : Level p u k) : u ≠ 0 := by
  rintro rfl
  exact ((level_iff hp).mp h).2 (dvd_zero _)

variable {q : ℕ} [Fact q.Prime]

theorem Level.valuation {x : ℤ_[q]} (h : Level (q : ℤ_[q]) x k) : x.valuation = k :=
  (padic_level (h.ne_zero PadicInt.prime_p)).unique PadicInt.prime_p h

def modelWeight (L : CubicTheory (q : ℤ_[q])) (quad : ℤ_[q] → ℕ)
    (z : ℤ_[q] × ℤ_[q]) : ℝ≥0∞ :=
  let a := z.1 ^ 2 - z.2 ^ 2
  let d := resolvent a z.2
  if (¬(q : ℤ_[q]) ∣ z.1 ∨ ¬(q : ℤ_[q]) ∣ z.2) ∧ a ≠ 0 ∧ d ≠ 0 then
    ENNReal.ofReal ((q : ℝ) ^ ((1 / 7 : ℝ) *
      ((↑((a ^ 4 * d ^ 3).valuation) : ℝ) -
       (2 * (L.exponent (specialized a z.2) : ℝ) + (quad d : ℝ)))))
  else 0

theorem modelWeight_level (L : CubicTheory (q : ℤ_[q])) (quad : ℤ_[q] → ℕ)
    {x y : ℤ_[q]} (hprim : ¬(q : ℤ_[q]) ∣ x ∨ ¬(q : ℤ_[q]) ∣ y)
    (ha : Level (q : ℤ_[q]) (x ^ 2 - y ^ 2) k) (hd : Level (q : ℤ_[q]) (resolvent (x ^ 2 - y ^ 2) y) j)
    (hq : quad (resolvent (x ^ 2 - y ^ 2) y) ≤ j) :
    let a := x ^ 2 - y ^ 2
    modelWeight L quad (x, y) = ENNReal.ofReal ((q : ℝ) ^ ((1 / 7 : ℝ) *
      (loss k j (L.exponent (specialized a y)) (quad (resolvent a y)) : ℝ))) := by
  have hp : Prime (q : ℤ_[q]) := PadicInt.prime_p
  have hd' := ((ha.pow hp 4).mul (hd.pow hp 3) hp).valuation
  dsimp only [modelWeight]
  rw [ite_eq_left ⟨hprim, ha.ne_zero hp, hd.ne_zero hp⟩, hd', loss,
    Nat.cast_sub (exponent_bound L hp ha hd hq)]
  push_cast
  rfl

end BeyondBox.SymmetricCover
