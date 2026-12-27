module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

/-!
# The binary quadratic form and its restricted minimum
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

/-- Primitive coefficients are allowed but are not required. -/
structure Quad where
  α : ℝ
  A : ℤ
  B : ℤ
  C : ℤ
  pos : 0 < A
  root : (A : ℝ) * α ^ 2 + B * α + C = 0
  irr : Irrational α

namespace Quad
variable (Q : Quad)

def D : ℤ := Q.B ^ 2 - 4 * Q.A * Q.C

def S : ℝ := Real.sqrt Q.D

def form (p q : ℤ) : ℤ := Q.A * p ^ 2 + Q.B * p * q + Q.C * q ^ 2

theorem A_pos : 0 < (Q.A : ℝ) := by exact_mod_cast Q.pos

theorem D_eq : (Q.D : ℝ) = (2 * Q.A * Q.α + Q.B) ^ 2 := by
  unfold D
  push_cast
  linear_combination -4 * (Q.A : ℝ) * Q.root

theorem S_eq : Q.S = |2 * Q.A * Q.α + Q.B| := by
  rw [S, Q.D_eq, Real.sqrt_sq_eq_abs]

theorem S_irr : Irrational Q.S := by
  have ht := (Q.irr.intCast_mul (show 2 * Q.A ≠ 0 by have := Q.pos; omega)).add_intCast Q.B
  push_cast at ht
  rw [Q.S_eq]
  rcases le_total 0 (2 * (Q.A : ℝ) * Q.α + Q.B) with h|h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    exact ht.neg

theorem D_nonsquare : ¬ IsSquare Q.D := (irrational_sqrt_intCast_iff.mp Q.S_irr).1

theorem S_pos : 0 < Q.S := lt_of_le_of_ne (Real.sqrt_nonneg _) Q.S_irr.ne_zero.symm

theorem D_pos : 0 < Q.D := by
  have h : 0 < (Q.D : ℝ) := Real.sqrt_pos.mp Q.S_pos
  exact_mod_cast h

theorem factor (p q : ℤ) :
    (Q.form p q : ℝ) = (p - Q.α * q) *
        (Q.A * (p - Q.α * q) + (2 * Q.A * Q.α + Q.B) * q) := by
  unfold form
  push_cast
  linear_combination (q : ℝ) ^ 2 * Q.root

theorem form_ne {p q : ℤ} (hne : p ≠ 0 ∨ q ≠ 0) : Q.form p q ≠ 0 := by
  by_cases hq : q = 0
  · subst q
    simpa [form] using mul_ne_zero Q.pos.ne' (pow_ne_zero 2 (hne.resolve_right (by simp)))
  have h₁ := (Q.irr.mul_intCast hq).ne_int p
  have h₂ := ((Q.irr.mul_intCast (mul_ne_zero Q.pos.ne' hq)).intCast_add
    (Q.A * p + Q.B * q)).ne_zero
  push_cast at h₂
  intro he
  have hf := Q.factor p q
  rw [he, Int.cast_zero] at hf
  apply h₂
  have hz := (mul_eq_zero.mp hf.symm).resolve_left (sub_ne_zero.mpr h₁.symm)
  linear_combination hz

theorem norm_bound (p q : ℤ) :
    (|Q.form p q| : ℤ) ≤ |Q.α * q - p| * (Q.S * |(q : ℝ)| + Q.A * |Q.α * q - p|) := by
  rw [Int.cast_abs, Q.factor, abs_mul, abs_sub_comm (p : ℝ)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul, abs_mul, abs_sub_comm (p : ℝ), abs_of_pos Q.A_pos, Q.S_eq, add_comm]

/-- For the restricted minimum we omit the residue class two modulo four. -/
def Allowed (restricted : Bool) (q : ℤ) : Prop := restricted = false ∨ q % 4 ≠ 2

theorem has_value (restricted : Bool) :
    ∃ n : ℕ, ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ Allowed restricted q ∧
      (Q.form p q).natAbs = n :=
  ⟨_, 1, 0, Or.inl one_ne_zero, Or.inr (by decide), rfl⟩

def minimum (restricted : Bool) : ℤ := Nat.find (Q.has_value restricted)

abbrev m : ℤ := Q.minimum false

theorem minimum_attained (r : Bool) :
    ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ Allowed r q ∧ |Q.form p q| = Q.minimum r := by
  obtain ⟨p,q,hpq,ha,he⟩ := Nat.find_spec (Q.has_value r)
  exact ⟨p,q,hpq,ha,by rw [minimum, ← he, Int.natCast_natAbs]⟩

theorem minimum_le {r : Bool} {p q : ℤ} (hne : p ≠ 0 ∨ q ≠ 0) (ha : Allowed r q) :
    Q.minimum r ≤ |Q.form p q| := by
  have h := Nat.find_min' (Q.has_value r) ⟨p,q,hne,ha,rfl⟩
  simpa [minimum] using (Int.ofNat_le.mpr h)

theorem minimum_ge_one (r : Bool) : 1 ≤ Q.minimum r := by
  obtain ⟨p,q,hpq,_,h⟩ := Q.minimum_attained r
  exact h ▸ Int.one_le_abs (Q.form_ne hpq)

theorem minimum_le_A (r : Bool) : Q.minimum r ≤ Q.A := by
  simpa [form, abs_of_pos Q.pos] using
    Q.minimum_le (r := r) (p := 1) (q := 0) (Or.inl one_ne_zero) (Or.inr (by decide))

theorem m_le_restricted : Q.m ≤ Q.minimum true := by
  obtain ⟨p,q,hpq,_,h⟩ := Q.minimum_attained true
  exact h ▸ Q.minimum_le hpq (Or.inl rfl)

theorem m_eq_of_monic (h : Q.A = 1) : Q.m = Q.A := by
  exact le_antisymm (Q.minimum_le_A _) (by rw [h]; exact Q.minimum_ge_one false)

theorem m_pos : 0 < (Q.m : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (Q.minimum_ge_one false)

theorem norm_min {r : Bool} {p q : ℤ} (hne : p ≠ 0 ∨ q ≠ 0) (ha : Allowed r q) :
    (Q.minimum r : ℝ) ≤ |Q.α * q - p| * (Q.S * |(q : ℝ)| + Q.A * |Q.α * q - p|) :=
  (Int.cast_le.mpr (Q.minimum_le hne ha)).trans (Q.norm_bound p q)

end Quad
end BeyondBox.PellGaps
