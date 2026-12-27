module

public import BeyondBox.SparseApplications.Cylinder
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Sharpness of the spatial exponent, including the cubic graph
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseApplications

open scoped Pointwise

namespace Cylinder

variable {p n d N : ℕ}

theorem power (d : ℕ) (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (x^d)^((d : ℝ)⁻¹) = x ∧ (x^((d : ℝ)⁻¹))^d = x := by
  have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · rw [← Real.rpow_natCast_mul hx,mul_inv_cancel₀ hp.ne',Real.rpow_one]
  rw [← Real.rpow_mul_natCast hx,inv_mul_cancel₀ hp.ne',Real.rpow_one]

theorem floor [Fact p.Prime] (n : ℕ) (hd : 1 ≤ d) (hp : N < p) :
    N^n * ⌊(N : ℝ)^((d : ℝ)⁻¹)⌋₊ ≤ (grid p n d N).card := by
  apply lower n hd hp
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.floor_le (show 0 ≤ (N : ℝ)^((d : ℝ)⁻¹) by positivity)) d
  rw [(power d hd (Nat.cast_nonneg N)).2,← Nat.cast_pow,Nat.cast_le] at h
  exact h

theorem cubic [Fact p.Prime] (hp : N < p) :
    ⌊(N : ℝ)^(3 : ℝ)⁻¹⌋₊ ≤ (grid p 0 3 N).card := by
  simpa using floor (d := 3) 0 (by decide) hp

/-- The exponent cannot be lowered even on the family of intervals,
with arbitrarily large N and the stronger height inequality N^d < p. -/
theorem sharp (n d : ℕ) (hd : 1 ≤ d) (s C : ℝ)
    (hs : s < (n : ℝ) + (d : ℝ)⁻¹) (M : ℕ) :
    ∃ (N p : ℕ) (_ : Fact p.Prime), M < N ∧ N^d < p ∧
      (interval p N).card = N ∧ (interval p N + interval p N).card ≤ 2 * N ∧
      C * (N : ℝ)^s < (grid p n d N).card := by
  let δ := (n : ℝ) + (d : ℝ)⁻¹ - s
  have hδ : 0 < δ := sub_pos.mpr hs
  obtain ⟨t,ht⟩ := exists_nat_gt (max (M : ℝ) ((max 1 C)^(δ⁻¹)))
  have hmt : M < t := Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) ht)
  have ht' : 1 ≤ t := Nat.succ_le_of_lt (Nat.zero_le M |>.trans_lt hmt)
  let N := t^d
  have hN : t ≤ N := le_self_pow₀ ht' (Nat.ne_of_gt hd)
  have hpos : 1 ≤ N := ht'.trans hN
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (N^d + 1)
  have : Fact p.Prime := ⟨hprime⟩
  have hNp : N < p := (le_self_pow₀ hpos (Nat.ne_of_gt hd)).trans_lt hp
  refine ⟨N,p,inferInstance,hmt.trans_le hN,hp,size hNp,by
    simpa [size hNp] using doubling hNp,?_⟩
  have hxr : 0 < (N : ℝ) := Nat.cast_pos.mpr hpos
  have hc : C < (N : ℝ)^δ := by
    have h₀ : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
    have h₁ : (max 1 C)^(δ⁻¹) < (N : ℝ) :=
      ((le_max_right _ _).trans_lt ht).trans_le (Nat.cast_le.mpr hN)
    have h := Real.rpow_lt_rpow (by positivity) h₁ hδ
    rw [← Real.rpow_mul h₀.le,inv_mul_cancel₀ hδ.ne',Real.rpow_one] at h
    exact (le_max_right _ _).trans_lt h
  have hroot : (N : ℝ)^((d : ℝ)⁻¹) = t := by
    rw [show N = t^d from rfl,Nat.cast_pow,(power d hd (Nat.cast_nonneg t)).1]
  have hl := lower (t := t) n hd hNp (show t^d ≤ N from le_rfl)
  refine (mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hxr s)).trans_le ?_
  rw [← Real.rpow_add hxr,show δ+s = (n : ℝ)+(d : ℝ)⁻¹ by unfold δ; ring,
    Real.rpow_add hxr,Real.rpow_natCast,hroot]
  exact_mod_cast hl

end Cylinder

end BeyondBox.SparseApplications
