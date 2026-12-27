module

public import BeyondBox.GranvilleTwists.Kernel
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Nonzero affine arguments and the projective point at infinity
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- The signed squarefree twists having an integral solution with
nonzero ordinate. -/
def IntegralSol (f : ℤ[X]) (d : ℤ) : Prop :=
  Squarefree d ∧ ∃ x y : ℤ, y ≠ 0 ∧ d * y^2 = f.eval x

abbrev IArg (f : ℤ[X]) := {x : ℤ // f.eval x ≠ 0}

def iValue (f : ℤ[X]) (x : IArg f) : ℤ := f.eval x.val
def iHeight {f : ℤ[X]} (x : IArg f) : ℝ := max 1 (x.val.natAbs : ℝ)

theorem integral_iff (f : ℤ[X]) (d : ℤ) :
    IntegralSol f d ↔ ∃ x : IArg f, True ∧ kernel (iValue f x) = d := by
  constructor
  · rintro ⟨hd, x, y, hy, h⟩
    have hx : f.eval x ≠ 0 := by rw [← h]; exact mul_ne_zero hd.ne_zero (pow_ne_zero 2 hy)
    exact ⟨⟨x, hx⟩, trivial, (kernel_unique (x := f.eval x) (q := y)
      hd (by exact_mod_cast hy) (by exact_mod_cast h.symm)).symm⟩
  · rintro ⟨x, -, rfl⟩
    exact ⟨kernel_squarefree _, x.val, squarePart (iValue f x),
      by exact_mod_cast (part_pos x.property).ne', (decomp _).symm⟩

/-- The signed squarefree twists having an affine rational solution with
nonzero ordinate. -/
def RationalSol (f : ℤ[X]) (d : ℤ) : Prop :=
  Squarefree d ∧ ∃ x y : ℚ, y ≠ 0 ∧ d * y^2 = (f.map (Int.castRingHom ℚ)).eval x

/-- Homogeneous binary form at the primitive representative with positive
denominator, or at `(1,0)`. -/
def binary (f : ℤ[X]) (n : ℕ) : Option ℚ → ℤ
  | none => f.coeff n
  | some x => ∑ i ∈ range (f.natDegree + 1),
      f.coeff i * x.num ^ i * (x.den : ℤ) ^ (n - i)

theorem binary_eval (f : ℤ[X]) {n : ℕ} (hn : f.natDegree ≤ n) (x : ℚ) :
    (binary f n (some x) : ℚ) =
      (f.map (Int.castRingHom ℚ)).eval x * (x.den : ℚ)^n := by
  rw [binary, Int.cast_sum, eval_map, eval₂_eq_sum_range, sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  have hin : i ≤ n := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hn
  have hnum : (x.num : ℚ) = x * (x.den : ℚ) := by
    exact (div_eq_iff (by exact_mod_cast x.den_nz : (x.den : ℚ) ≠ 0)).mp x.num_div_den
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.coe_castRingHom, hnum]
  rw [mul_pow]
  simp only [mul_assoc]
  rw [← pow_add, Nat.add_sub_of_le hin]

abbrev RArg (f : ℤ[X]) (n : ℕ) := {x : Option ℚ // binary f n x ≠ 0}

def rValue (f : ℤ[X]) (n : ℕ) (x : RArg f n) : ℤ := binary f n x.val
def affine {f : ℤ[X]} {n : ℕ} (x : RArg f n) : Prop := x.val ≠ none

def rHeight {f : ℤ[X]} {n : ℕ} (x : RArg f n) : ℝ :=
  match x.val with
  | none => 1
  | some q => max (q.num.natAbs : ℝ) q.den

theorem infinity_finite (f : ℤ[X]) (n : ℕ) :
    ∃ B : Finset (RArg f n), B.card ≤ 1 ∧ ∀ x, ¬ affine x → x ∈ B := by
  by_cases h : binary f n none = 0
  · exact ⟨∅, by simp, fun x hx ↦ False.elim
      (x.property (by rwa [show x.val = none from not_not.mp hx]))⟩
  · exact ⟨{⟨none, h⟩}, by simp, fun x hx ↦ mem_singleton.mpr (Subtype.ext (show x.val = none from not_not.mp hx))⟩

theorem rational_iff (f : ℤ[X]) {k : ℕ} (hn : f.natDegree ≤ 2*k) (d : ℤ) :
    RationalSol f d ↔ ∃ x : RArg f (2*k), affine x ∧ kernel (rValue f (2*k) x) = d := by
  constructor
  · rintro ⟨hd, x, y, hy, h⟩
    have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have he : (binary f (2*k) (some x) : ℚ) = d * (y * (x.den:ℚ)^k)^2 := by
      rw [binary_eval f hn, ← h, mul_pow, ← pow_mul, mul_comm k 2, mul_assoc]
    have hq := mul_ne_zero hy (pow_ne_zero k hden)
    have hx : binary f (2*k) (some x) ≠ 0 := by
      have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne_zero
      exact_mod_cast (show (binary f (2*k) (some x) : ℚ) ≠ 0 from
        by rw [he]; exact mul_ne_zero this (pow_ne_zero 2 hq))
    exact ⟨⟨some x, hx⟩, by simp [affine], (kernel_unique hd hq he).symm⟩
  · rintro ⟨⟨_ | x, hx⟩, ha, rfl⟩
    · exact False.elim (ha rfl)
    have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hp : (squarePart (binary f (2*k) (some x)) : ℚ) ≠ 0 :=
      by exact_mod_cast (part_pos hx).ne'
    refine ⟨kernel_squarefree _, x, (squarePart (binary f (2*k) (some x)) : ℚ) /
      (x.den:ℚ)^k, div_ne_zero hp (pow_ne_zero k hden), ?_⟩
    rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero 2 (pow_ne_zero k hden)),
      ← pow_mul, mul_comm k 2, ← binary_eval f hn]
    exact_mod_cast (decomp (binary f (2*k) (some x))).symm

end BeyondBox.GranvilleTwists
