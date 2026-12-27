module

public import BeyondBox.SquareAlgebra.Denominator
public import BeyondBox.SquareAlgebra.Lift
public import BeyondBox.SquareAlgebra.Factors
public import Mathlib.Data.Nat.Squarefree

/-!
# Local cases for an admissible square divisor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron Polynomial

/-- The residue factor patterns for the affine quintic. -/
structure SmallPattern (d u v : ℤ) : Prop where
  unit₂ : ¬ (2 : ℤ) ∣ d
  unit₃ : ¬ (3 : ℤ) ∣ d
  irreducible₂ : Irreducible (fPoly ((u : ZMod 2) / d) ((v : ZMod 2) / (d : ZMod 2) ^ 3))
  reduction₃ : fPoly ((u : ZMod 3) / d) ((v : ZMod 3) / (d : ZMod 3) ^ 3) =
    (X - 1) * (X + 1) * (X ^ 3 + X ^ 2 - 1)
  irreducible₃ : Irreducible (X ^ 3 + X ^ 2 - 1 : (ZMod 3)[X])

theorem small_pattern {d u v : ℤ} (hu : u ≡ d [ZMOD 12]) (hv : v ≡ d ^ 3 [ZMOD 12])
    (h₂ : ¬ (2 : ℤ) ∣ d) (h₃ : ¬ (3 : ℤ) ∣ d) : SmallPattern d u v := by
  obtain ⟨hu₂, hv₂⟩ := affine_congr (p := 2) (by decide) h₂ hu hv
  obtain ⟨hu₃, hv₃⟩ := affine_congr (p := 3) (by decide) h₃ hu hv
  exact ⟨h₂, h₃, by rw [hu₂, hv₂]; exact irreducible_mod_two,
    by rw [hu₃, hv₃, f_mod_three], irreducible_three⟩

/-- The cases passed to a tame specialization argument. -/
inductive LocalCase (d u v : ℤ) (n q p : ℕ) : Prop where
  | good (hd : ¬ (p : ℤ) ∣ d) (hr : ¬ (p : ℤ) ∣ R d u v)
  | infty (hp : 5 < p) (hd : (p : ℤ) ∣ d) (hr : ¬ (p : ℤ) ∣ R d u v)
      (hs : DenominatorSimple (u : ZMod p) v)
  | once (hp : 5 < p) (hd : ¬ (p : ℤ) ∣ d * J d u) (hr : (p : ℤ) ∣ R d u v)
      (hr' : ¬ (p : ℤ) ^ 2 ∣ R d u v) (hs : Rv (d : ZMod p) u v ≠ 0)
      (hn : p ∣ n) (hq : ¬ p ∣ q)
  | twice (hp : 5 < p) (hd : ¬ (p : ℤ) ∣ d * J d u) (hr : (p : ℤ) ^ 2 ∣ R d u v)
      (hr' : ¬ (p : ℤ) ^ 3 ∣ R d u v) (hs : Rv (d : ZMod p) u v ≠ 0)
      (hn : ¬ p ∣ n) (hq : p ∣ q)

private theorem once_only {n q p : ℕ} (hp : p.Prime) (hn : Squarefree n) (hnp : p ∣ n)
    (hqp : ¬ p ∣ q) : ¬ p ^ 2 ∣ n * q ^ 2 := by
  obtain ⟨m, rfl⟩ := hnp
  intro h
  rw [sq p, mul_assoc, Nat.mul_dvd_mul_iff_left hp.pos] at h
  have hm := (hp.dvd_mul.mp h).resolve_right (fun h => hqp (hp.dvd_of_dvd_pow h))
  exact Nat.squarefree_iff_prime_squarefree.mp hn p hp (Nat.mul_dvd_mul_left p hm)

private theorem twice_only {n q p : ℕ} (hp : p.Prime) (hq : Squarefree q) (hnp : ¬ p ∣ n)
    (hqp : p ∣ q) : ¬ p ^ 3 ∣ n * q ^ 2 := by
  obtain ⟨m, rfl⟩ := hqp
  intro h
  rw [pow_succ p 2, mul_pow, mul_left_comm n, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at h
  have hm := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_left hnp)
  exact Nat.squarefree_iff_prime_squarefree.mp hq p hp (Nat.mul_dvd_mul_left p hm)

theorem local_case {d u v : ℤ} {n q p : ℕ} (hp : p.Prime)
    (hu : p ≤ 5 → ¬ (p : ℤ) ∣ d ∧ ¬ (p : ℤ) ∣ R d u v)
    (hs : (p : ℤ) ∣ R d u v → ¬ (p : ℤ) ∣ d * J d u)
    (he : -R d u v = (n : ℤ) * (q : ℤ) ^ 2)
    (hn : Squarefree n) (hq : Squarefree q) (hc : n.Coprime q) :
    LocalCase d u v n q p := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hr : (p : ℤ) ∣ R d u v
  · have h5 : 5 < p := lt_of_not_ge (fun h => (hu h).2 hr)
    have hd := hs hr
    have hj := mt (ZMod.intCast_zmod_eq_zero_iff_dvd (d * J d u) p).mp hd
    rw [Int.cast_mul, cast_J] at hj
    have h₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd (R d u v) p).mpr hr
    rw [cast_R] at h₀
    have hv : Rv (d : ZMod p) u v ≠ 0 := R_simple _ _ _ (two_ne_zero h5.le) hj h₀
    have e (k : ℕ) : (p : ℤ)^k ∣ R d u v ↔ p^k ∣ n * q^2 := by
      rw [← dvd_neg, he]
      norm_cast
    by_cases hqp : p ∣ q
    · have hnp : ¬ p ∣ n := by
        intro hi
        have ht := Nat.dvd_gcd hi hqp
        rw [hc.gcd_eq_one] at ht
        exact hp.not_dvd_one ht
      exact .twice h5 hd ((e 2).mpr (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqp _) _))
        (mt (e 3).mp (twice_only hp hq hnp hqp)) hv hnp hqp
    · have hnq : p ∣ n * q^2 := by simpa using (e 1).mp (by simpa using hr)
      have hnp := (hp.dvd_mul.mp hnq).resolve_right (fun h => hqp (hp.dvd_of_dvd_pow h))
      exact .once h5 hd hr (mt (e 2).mp (once_only hp hn hnp hqp)) hv hnp hqp
  · by_cases hd : (p : ℤ) ∣ d
    · exact .infty (lt_of_not_ge fun h => (hu h).1 hd) hd hr (denominator_simple_mod hd hr)
    · exact .good hd hr

end BeyondBox.SquareAlgebra
