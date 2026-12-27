module

public import BeyondBox.SquareSieve.Primes
public import BeyondBox.SquareSieve.Small

/-!
# Admissible triples and the exact range of their squarefree remainders
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron

/-- The box bounds used in the final sieve. -/
structure Geometry (H : ℝ) (x : Triple) : Prop where
  d_pos : 0 < x.1
  d_size : (x.1.natAbs : ℝ) ≤ 2 * H
  u_size : (x.2.1.natAbs : ℝ) ≤ H
  v_size : (x.2.2.natAbs : ℝ) ≤ 3 * H ^ 3
  branch_lo : 7000 * H ^ 9 ≤ ((-R x.1 x.2.1 x.2.2 : ℤ) : ℝ)
  branch_hi : ((-R x.1 x.2.1 x.2.2 : ℤ) : ℝ) ≤ 7200 * H ^ 9
  real : ∃ s : Finset ℝ, s.card = 5 ∧ ∀ z ∈ s,
    f ((x.2.1 : ℝ) / x.1) ((x.2.2 : ℝ) / (x.1 : ℝ) ^ 3) z = 0

/-- The two arithmetic conditions already imposed by the congruence count. -/
structure Raw (H : ℝ) (q : ℕ) (x : Triple) : Prop extends Geometry H x where
  divides : (q : ℤ) ^ 2 ∣ R x.1 x.2.1 x.2.2
  unit_q : ∀ p : ℕ, p.Prime → p ∣ q → ¬ (p : ℤ) ∣ x.1 * J x.1 x.2.1

structure Point (P a : ℕ) (H κ : ℝ) (q : ℕ) (x : Triple) : Prop extends Raw H q x where
  large : 1 < H
  sep : Separated H κ
  primes : Qrange H κ q
  local_class : fixed P a x
  clean : Clean q x

def suitable (P a : ℕ) (κ H : ℝ) (x : Triple) : Prop := ∃ q, Point P a H κ q x

/-- A precise interface for the local field calculation. -/
structure Admissible (a n q : ℕ) (x : Triple) : Prop where
  d_pos : 0 < x.1
  primitive : IsCoprime x.1 x.2.1
  d_squarefree : Squarefree x.1.natAbs
  congr_u : x.2.1 ≡ x.1 [ZMOD 12]
  congr_v : x.2.2 ≡ x.1 ^ 3 [ZMOD 12]
  congr_d : x.1 ≡ -(a : ℤ) [ZMOD 4]
  units : ∀ p : ℕ, p.Prime → p ≤ 5 → ¬ (p : ℤ) ∣ x.1 ∧ ¬ (p : ℤ) ∣ R x.1 x.2.1 x.2.2
  smooth : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ R x.1 x.2.1 x.2.2 → ¬ (p : ℤ) ∣ x.1 * J x.1 x.2.1
  exact_square : -R x.1 x.2.1 x.2.2 = (n : ℤ) * (q : ℤ) ^ 2
  q_squarefree : Squarefree q
  coprime : n.Coprime q
  nontrivial : 1 < n
  squarefree : Squarefree n
  congr : n % 4 = a
  real : ∃ s : Finset ℝ, s.card = 5 ∧ ∀ z ∈ s,
    f ((x.2.1 : ℝ) / x.1) ((x.2.2 : ℝ) / (x.1 : ℝ) ^ 3) z = 0

def Realized (a n : ℕ) : Prop := ∃ q x, Admissible a n q x

variable {P a q : ℕ} {H κ : ℝ} {x : Triple}

theorem Point.positive (h : Point P a H κ q x) : 0 < -R x.1 x.2.1 x.2.2 := by
  have hp := zero_lt_one.trans h.large
  exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < 7000 * H ^ 9) h.branch_lo

theorem Point.eq (h : Point P a H κ q x) :
    -R x.1 x.2.1 x.2.2 = (remainder q x : ℤ) * (q : ℤ) ^ 2 :=
  remainder_eq h.positive h.divides

theorem Point.size (h : Point P a H κ q x) :
    (7000 / 64) * H ^ (9 - 2 * κ) ≤ remainder q x ∧
      (remainder q x : ℝ) ≤ 7200 * H ^ (9 - 2 * κ) := by
  have hh := zero_lt_one.trans h.large
  have he : ((-R x.1 x.2.1 x.2.2 : ℤ) : ℝ) = (remainder q x : ℝ) * (q : ℝ) ^ 2 := by
    rw [h.eq]
    norm_cast
  have hn : H ^ (9 - 2 * κ) * (H ^ κ) ^ 2 = H ^ 9 := by
    rw [sq, ← Real.rpow_add hh, ← Real.rpow_add hh,
      show 9 - 2 * κ + (κ + κ) = 9 by ring, Real.rpow_ofNat]
  have hp := Real.rpow_pos_of_pos hh κ
  obtain ⟨h₁,h₂⟩ := h.primes.bounds hh
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < (8 * H ^ κ) ^ 2 by positivity)
    calc
      _ = 7000 * H ^ 9 := by rw [← hn]; ring
      _ ≤ (remainder q x : ℝ) * (q : ℝ) ^ 2 := h.branch_lo.trans_eq he
      _ ≤ _ := by gcongr
  · apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    calc
      _ ≤ (remainder q x : ℝ) * (q : ℝ) ^ 2 := by gcongr
      _ ≤ 7200 * H ^ 9 := he.symm.trans_le h.branch_hi
      _ = _ := by rw [← hn]; ring

theorem Point.admissible (h : Point P a H κ q x) (hP : 200 ≤ P)
    (ha : a = 1 ∨ a = 3) (hk : κ < 25 / 16) : Admissible a (remainder q x) q x := by
  obtain ⟨hu, hv, hd⟩ := fixed_congr h.local_class ha hP
  have hone : 1 < remainder q x := by
    have hpow := Real.one_le_rpow h.large.le (show 0 ≤ 9 - 2 * κ by linarith)
    exact_mod_cast (show (1 : ℝ) < remainder q x by linarith [h.size.1])
  have hodd : Odd (q : ℤ) := by
    have h2 : ¬ (2 : ℤ) ∣ q := by
      intro hq
      apply (fixed_units h.local_class Nat.prime_two (by omega)).2
      exact hq.trans ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h.divides)
    rw [Int.odd_iff]
    omega
  have hcongr : remainder q x % 4 = a := by
    have he := SquareAlgebra.remainder_congr hu hv
      (show (a : ℤ) = 1 ∨ (a : ℤ) = 3 by omega) hd hodd h.eq
    have hm : remainder q x ≡ a [MOD 4] := Int.natCast_modEq_iff.mp he
    exact (show remainder q x % 4 = a % 4 from hm).trans (Nat.mod_eq_of_lt (by omega))
  exact ⟨h.d_pos, h.clean.primitive, h.clean.d_squarefree h.divides, hu, hv, hd,
    fun p hp hle => fixed_units h.local_class hp (by omega), fun _ hp => h.clean.branch hp,
    h.eq, h.primes.squarefree h.sep, h.clean.coprime h.eq, hone, h.clean.squarefree h.eq,
    hcongr, h.real⟩

end BeyondBox.SquareSieve
