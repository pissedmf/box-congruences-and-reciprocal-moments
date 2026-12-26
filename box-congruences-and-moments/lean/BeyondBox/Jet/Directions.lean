module

public import BeyondBox.Jet.Wronskian
public import Mathlib.Tactic.LinearCombination

/-!
# Rank one propagates to all iterated derivatives

The allowed derivations only have to be closed under brackets. They
need not form a vector space over the ambient field.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.Jet

variable {F : Type*} [Field F] {m n : ℕ} {D B : Derivation ℤ F F}

structure Direction (F : Type*) [Field F] where
  X : F
  Y : F
  allowed : Set (Derivation ℤ F F)
  bracket : ∀ B ∈ allowed, ∀ A ∈ allowed, ⁅B,A⁆ ∈ allowed
  main : Derivation ℤ F F
  admissible : main ∈ allowed
  active : main X ≠ 0
  plane : ∀ B ∈ allowed, main X * B Y = B X * main Y

namespace Direction

variable (U : Direction F) {u v : F}

def delta : Derivation ℤ F F := (U.main U.X)⁻¹ • U.main

theorem normalize (u : F) : U.main U.X * U.delta u = U.main u := by
  rw [delta,smul_apply,smul_eq_mul,mul_inv_cancel_left₀ U.active]

theorem first : U.delta U.X = 1 :=
  mul_left_cancel₀ U.active ((U.normalize _).trans (mul_one _).symm)

def Tangent (u : F) : Prop := ∀ B ∈ U.allowed, B u = B U.X * U.delta u

theorem horizontal : U.Tangent U.X := fun _ _ => by rw [U.first,mul_one]

theorem vertical : U.Tangent U.Y := by
  intro B hB
  apply mul_left_cancel₀ U.active
  rw [U.plane B hB,mul_left_comm (U.main U.X),U.normalize]

variable {U}

theorem Tangent.mul (h : U.Tangent u) (g : U.Tangent v) : U.Tangent (u*v) := by
  intro B hB
  rw [Derivation.leibniz,Derivation.leibniz,h B hB,g B hB,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul]
  ring

theorem Tangent.pow (h : U.Tangent u) (n : ℕ) : U.Tangent (u^n) := by
  intro B hB
  rw [Derivation.leibniz_pow,Derivation.leibniz_pow,h B hB]
  simp only [smul_eq_mul,nsmul_eq_mul]
  ring

theorem Tangent.derive (h : U.Tangent u) : U.Tangent (U.delta u) := by
  intro B hB
  have hh := h _ (U.bracket B hB U.main U.admissible)
  rw [Derivation.commutator_apply,Derivation.commutator_apply,
    h B hB,h U.main U.admissible,Derivation.leibniz,Derivation.leibniz] at hh
  simp only [smul_eq_mul] at hh
  apply mul_left_cancel₀ U.active
  rw [mul_left_comm (U.main U.X),U.normalize]
  linear_combination hh

theorem Tangent.all (h : U.Tangent u) (n : ℕ) : U.Tangent (jet U.delta n u) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [step]; exact ih.derive

end Direction

end BeyondBox.Jet
