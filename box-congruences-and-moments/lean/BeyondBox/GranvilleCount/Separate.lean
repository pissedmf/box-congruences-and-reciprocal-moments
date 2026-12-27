module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Derivative valuation bounds separate nearby roots
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.GranvilleCount

/-- An integral Bézout relation with nonzero constant right hand side. -/
structure Certificate (f : ℤ[X]) where
  D : ℤ
  ne : D ≠ 0
  a : ℤ[X]
  b : ℤ[X]
  eq : f * a + f.derivative * b = C D

variable {p c s : ℕ} {x y u v : ℤ} {f : ℤ[X]}

def DerivativeCap (f : ℤ[X]) (p c : ℕ) : Prop :=
  ∀ x : ℤ, (p:ℤ)^(c+1) ∣ f.eval x → ¬ (p:ℤ)^(c+1) ∣ f.derivative.eval x

def Simple (f : ℤ[X]) (p : ℕ) : Prop :=
  ∀ x : ℤ, (p:ℤ) ∣ f.eval x → ¬ (p:ℤ) ∣ f.derivative.eval x

theorem simple_iff : Simple f p ↔ DerivativeCap f p 0 := by
  simp only [Simple, DerivativeCap, zero_add, pow_one]

theorem Certificate.derivative (C : Certificate f) (hD : ¬ (p:ℤ)^(c+1) ∣ C.D) :
    DerivativeCap f p c := by
  intro x hx hx'
  have he := congrArg (Polynomial.eval x) C.eq
  rw [eval_add, eval_mul, eval_mul, eval_C] at he
  apply hD
  rw [← he]
  exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hx' _)

theorem Certificate.simple (C : Certificate f) (hp : p.Prime)
    (h : p ∉ C.D.natAbs.primeFactors) : Simple f p := by
  rw [simple_iff]
  apply C.derivative
  simp only [zero_add, pow_one]
  intro hd
  exact h (Nat.mem_primeFactors.mpr ⟨hp,by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd,
    Int.natAbs_ne_zero.mpr C.ne⟩)

theorem Certificate.valuation (C : Certificate f) (hp : p.Prime) :
    DerivativeCap f p (C.D.natAbs.factorization p) := by
  apply C.derivative
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast,
    hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr C.ne)]
  omega

theorem drop_power (hp : p.Prime) (h : (p:ℤ)^s ∣ u*v) (hv : ¬ (p:ℤ)^(c+1) ∣ v) :
    (p:ℤ)^(s-c) ∣ u := by
  by_cases hu : u = 0
  · simp [hu]
  have hv' : v ≠ 0 := fun he ↦ hv (by simp [he])
  have hu' := Int.natAbs_ne_zero.mpr hu
  have hv'' := Int.natAbs_ne_zero.mpr hv'
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast,
    hp.pow_dvd_iff_le_factorization hv''] at hv
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast,
    Int.natAbs_mul, hp.pow_dvd_iff_le_factorization (mul_ne_zero hu' hv''),
    Nat.factorization_mul hu' hv'', add_apply] at h
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast,
    hp.pow_dvd_iff_le_factorization hu']
  omega

/-- This replaces the appeal to an actual p-adic zero in the bad-prime
bound. Taylor expansion controls the diameter of each residue fiber. -/
theorem DerivativeCap.separate (hd : DerivativeCap f p c) (hp : p.Prime) (hs : c < s)
    (hx : (p:ℤ)^s ∣ f.eval x) (hy : (p:ℤ)^s ∣ f.eval y)
    (hxy : (p:ℤ)^(c+1) ∣ y-x) : (p:ℤ)^(s-c) ∣ y-x := by
  obtain ⟨t,ht⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add x (y-x)
  rw [show x + (y-x) = y by ring] at ht
  have he : (y-x) * (t*(y-x)+f.derivative.eval x) = f.eval y - f.eval x := by
    rw [← ht]
    ring
  apply drop_power (v := t*(y-x)+f.derivative.eval x) hp
  · rw [he]
    exact dvd_sub hy hx
  · intro hv
    apply hd x (dvd_trans (pow_dvd_pow _ hs) hx)
    simpa only [add_sub_cancel_left] using dvd_sub hv (dvd_mul_of_dvd_right hxy t)

end BeyondBox.GranvilleCount
