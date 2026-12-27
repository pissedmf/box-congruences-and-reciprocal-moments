module

public import BeyondBox.Icosahedron.Quintic
public import Mathlib.Algebra.Field.ZMod

/-!
# Congruences at the small primes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron

theorem cast_R {K : Type*} [CommRing K] (d u v : ℤ) :
    ((R d u v : ℤ) : K) = R (d : K) u v := by
  unfold R
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]

theorem cast_J {K : Type*} [CommRing K] (d u : ℤ) :
    ((J d u : ℤ) : K) = J (d : K) u := by
  unfold J
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

/-- The affine point is (1,1) at both small primes. -/
theorem affine_congr {d u v : ℤ} {p : ℕ} [Fact p.Prime] (hp : (p : ℤ) ∣ 12)
    (hd : ¬ (p : ℤ) ∣ d) (hu : u ≡ d [ZMOD 12]) (hv : v ≡ d ^ 3 [ZMOD 12]) :
    (u : ZMod p) / d = 1 ∧ (v : ZMod p) / (d : ZMod p) ^ 3 = 1 := by
  have h : (d : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd
  rw [(ZMod.intCast_eq_intCast_iff _ _ p).mpr (hu.of_dvd hp),
    (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hv.of_dvd hp), Int.cast_pow,
    div_self h, div_self (pow_ne_zero 3 h)]
  exact ⟨rfl, rfl⟩

theorem F_special : F (1 : ℤ) 1 = 102913 := by decide

theorem branch_congr {d u v : ℤ} (hu : u ≡ d [ZMOD 12]) (hv : v ≡ d ^ 3 [ZMOD 12]) :
    R d u v ≡ d ^ 9 [ZMOD 12] := by
  have h := (ZMod.intCast_eq_intCast_iff u d 12).mpr hu
  have k := (ZMod.intCast_eq_intCast_iff v (d ^ 3) 12).mpr hv
  have hc : F (1 : ZMod 12) 1 = 1 := by decide
  apply (ZMod.intCast_eq_intCast_iff _ _ 12).mp
  rw [cast_R, h, k, Int.cast_pow, Int.cast_pow]
  simpa [hc] using R_weight (d : ZMod 12) 1 1 1

theorem branch_congr_fixed {d u v a : ℤ} (hu : u ≡ d [ZMOD 12]) (hv : v ≡ d ^ 3 [ZMOD 12])
    (ha : a = 1 ∨ a = 3) (h3 : d ≡ 1 [ZMOD 3]) (h4 : d ≡ -a [ZMOD 4]) :
    R d u v ≡ 1 [ZMOD 3] ∧ -R d u v ≡ a [ZMOD 4] := by
  have h := branch_congr hu hv
  constructor
  · exact (h.of_dvd (by decide : (3 : ℤ) ∣ 12)).trans (by simpa using h3.pow 9)
  · apply (h.of_dvd (by decide : (4 : ℤ) ∣ 12)).neg.trans
    apply (h4.pow 9).neg.trans
    rcases ha with rfl | rfl <;> decide

theorem remainder_congr {d u v a n q : ℤ} (hu : u ≡ d [ZMOD 12]) (hv : v ≡ d ^ 3 [ZMOD 12])
    (ha : a = 1 ∨ a = 3) (h4 : d ≡ -a [ZMOD 4]) (hq : Odd q)
    (he : -R d u v = n * q ^ 2) : n ≡ a [ZMOD 4] := by
  have hsq : q ^ 2 ≡ 1 [ZMOD 4] := by
    obtain ⟨k, rfl⟩ := hq
    rw [Int.modEq_iff_dvd]
    exact ⟨-k ^ 2 - k, by ring⟩
  have hm : n * q ^ 2 ≡ n [ZMOD 4] := by simpa using hsq.mul_left n
  apply hm.symm.trans
  rw [← he]
  apply ((branch_congr hu hv).of_dvd (by decide : (4 : ℤ) ∣ 12)).neg.trans
  apply (h4.pow 9).neg.trans
  rcases ha with rfl | rfl <;> decide

end BeyondBox.SquareAlgebra
