module

public import BeyondBox.TwistFrames.Basic
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Affine roots, modular reduction and the discriminant identity
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistRootBounds

open BeyondBox.TwistFrames

def f (A B x : ℤ) : ℤ := x ^ 3 + A * x + B

def disc (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

def deriv (A x : ℤ) : ℤ := 3 * x ^ 2 + A

def coef (A B x : ℤ) : ℤ := 4 * A ^ 2 + 3 * x * (2 * A * x - 3 * B)

def roots (A B : ℤ) (m : ℕ) : Finset ℕ :=
  (range m).filter fun x : ℕ => (m : ℤ) ∣ f A B x

variable {A B x y m : ℤ} {p k : ℕ}

theorem roots_mem {m x : ℕ} : x ∈ roots A B m ↔ x < m ∧ (m : ℤ) ∣ f A B x := by
  rw [roots, mem_filter, mem_range]

theorem bezout (A B x : ℤ) :
    disc A B = coef A B x * deriv A x - 9 * (2 * A * x - 3 * B) * f A B x := by
  unfold disc coef deriv f
  ring

theorem coprime_of_prime (hp : p.Prime) (h : ¬ (p : ℤ) ∣ x) : IsCoprime (p : ℤ) x := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  change (Int.natAbs (p : ℤ)).Coprime x.natAbs
  rw [Int.natAbs_natCast, hp.coprime_iff_not_dvd]
  exact fun he => h ((Int.dvd_natAbs).mp (by exact_mod_cast he))

theorem f_congr (h : m ∣ f A B x) (he : m ∣ y - x) : m ∣ f A B y := by
  have hid : f A B y = f A B x + (y - x) * (x ^ 2 + x * y + y ^ 2 + A) := by
    unfold f
    ring
  rw [hid]
  exact dvd_add h (dvd_mul_of_dvd_left he _)

theorem reduce {n m x : ℕ} (hm : 0 < m) (hd : m ∣ n) (hx : x ∈ roots A B n) :
    x % m ∈ roots A B m := by
  refine roots_mem.mpr ⟨Nat.mod_lt _ hm, f_congr
    ((show (m : ℤ) ∣ n by exact_mod_cast hd).trans (roots_mem.mp hx).2) ?_⟩
  exact Nat.modEq_iff_dvd.mp (by simp [Nat.ModEq])

theorem diff_disc (hx : m ∣ f A B x) (hy : m ∣ f A B y) :
    m ∣ (y - x) * (disc A B + (y - x) * ((y + 2 * x) * coef A B x)) := by
  have he : (y - x) * (disc A B + (y - x) * ((y + 2 * x) * coef A B x)) =
      coef A B x * (f A B y - f A B x) -
        9 * (2 * A * x - 3 * B) * (y - x) * f A B x := by
    rw [bezout A B x]
    unfold f deriv
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_sub hy hx) _) (dvd_mul_of_dvd_right hx _)

theorem good_diff (hp : p.Prime) (hg : ¬ (p : ℤ) ∣ disc A B)
    (hx : (p : ℤ) ^ k ∣ f A B x) (hy : (p : ℤ) ^ k ∣ f A B y)
    (he : (p : ℤ) ∣ y - x) : (p : ℤ) ^ k ∣ y - x := by
  apply IsCoprime.dvd_of_dvd_mul_right _ (diff_disc hx hy)
  apply IsCoprime.pow_left
  apply coprime_of_prime hp
  intro hd
  exact hg ((dvd_add_left (dvd_mul_of_dvd_left he _)).mp hd)

/-- At a bad prime, imposing a second residue modulo the discriminant
squared costs a constant independent of the exponent. -/
theorem scaled_diff (hp : p.Prime)
    (hx : (p : ℤ) ^ k ∣ f A B x) (hy : (p : ℤ) ^ k ∣ f A B y)
    (he : (p : ℤ) ∣ y - x) (hs : disc A B ^ 2 ∣ y - x) :
    (p : ℤ) ^ k ∣ (y - x) * disc A B := by
  obtain ⟨t, ht⟩ := hs
  have ht' : y - x = disc A B * (disc A B * t) := by rw [ht]; ring
  rw [ht'] at he
  have hd : (p : ℤ) ∣ disc A B * t :=
    ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp he).elim
      (fun h => dvd_mul_of_dvd_left h t) id
  let W := (y + 2 * x) * coef A B x
  have hc : IsCoprime (p : ℤ) (1 + disc A B * t * W) := by
    obtain ⟨r, hr⟩ := hd
    exact ⟨-(r * W), 1, by rw [hr]; ring⟩
  apply hc.pow_left.dvd_of_dvd_mul_right
  have h := diff_disc hx hy
  change (p : ℤ) ^ k ∣ (y - x) * (disc A B + (y - x) * W) at h
  rw [ht'] at h ⊢
  convert h using 1
  ring

end BeyondBox.TwistRootBounds
