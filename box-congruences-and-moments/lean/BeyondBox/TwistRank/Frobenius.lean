module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Prime-degree obstructions for the cubic with constant term one
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistRank

/-- Mazur's list of prime degrees. -/
def Listed (p : ℕ) : Prop :=
  p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
    p = 37 ∨ p = 43 ∨ p = 67 ∨ p = 163

def points (l : ℕ) : ℕ :=
  ∑ x ∈ range l, #((range l).filter fun y => (y^2+x)%l = (x^3+1)%l)

def frobeniusTrace (l : ℕ) : ℤ := (l : ℤ) - points l

theorem trace_three : frobeniusTrace 3 = -3 := by decide
theorem trace_five : frobeniusTrace 5 = -2 := by decide
theorem trace_nineteen : frobeniusTrace 19 = -2 := by decide

/-- The good reduction permutations on the three roots have respectively
zero and one fixed point, giving a three-cycle and a transposition. -/
theorem root_patterns :
    #((range 3).filter fun x => (x^3 + 1)%3 = x) = 0 ∧
    #((range 5).filter fun x => (x^3 + 1)%5 = x) = 1 := by decide

def GoodProbe (l : ℕ) : Prop := l = 3 ∨ l = 5 ∨ l = 19

set_option maxRecDepth 4096 in
/-- This tests for a linear factor directly, including in characteristic two. -/
theorem no_frobenius_root {p : ℕ} (hp : Listed p) :
    ∃ l, GoodProbe l ∧ p ≠ l ∧
      ∀ x : ZMod p, x^2 - (frobeniusTrace l : ZMod p)*x + l ≠ 0 := by
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3, Or.inl rfl, by decide, by rw [trace_three]; decide⟩
  · exact ⟨5, Or.inr (Or.inl rfl), by decide, by rw [trace_five]; decide⟩
  · exact ⟨3, Or.inl rfl, by decide, by rw [trace_three]; decide⟩
  · exact ⟨5, Or.inr (Or.inl rfl), by decide, by rw [trace_five]; decide⟩
  · exact ⟨3, Or.inl rfl, by decide, by rw [trace_three]; decide⟩
  · exact ⟨19, Or.inr (Or.inr rfl), by decide, by rw [trace_nineteen]; decide⟩
  · exact ⟨3, Or.inl rfl, by decide, by rw [trace_three]; decide⟩
  · exact ⟨5, Or.inr (Or.inl rfl), by decide, by rw [trace_five]; decide⟩
  · exact ⟨19, Or.inr (Or.inr rfl), by decide, by rw [trace_nineteen]; decide⟩
  · exact ⟨5, Or.inr (Or.inl rfl), by decide, by rw [trace_five]; decide⟩
  · exact ⟨5, Or.inr (Or.inl rfl), by decide, by rw [trace_five]; decide⟩
  · exact ⟨5, Or.inr (Or.inl rfl), by decide, by rw [trace_five]; decide⟩

end BeyondBox.TwistRank
