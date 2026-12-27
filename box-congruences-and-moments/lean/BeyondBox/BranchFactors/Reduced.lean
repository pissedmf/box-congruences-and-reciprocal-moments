module

public import BeyondBox.BranchFactors.Tame
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Reduced branch height and the repeated-factor weight
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.BranchFactors

variable {τ : Type*}

/-- The finite height balls are recorded by a bound, to allow arbitrary
models for primitive vectors or parameters. -/
structure Reduced (τ : Type*) where
  h : τ → ℝ
  h_one : ∀ t, 1 ≤ h t
  F : τ → ℕ
  nonzero : ∀ t, 0 < F t
  r : ℕ
  C : ℝ
  C_pos : 0 < C
  growth : ∀ t, (F t : ℝ) ≤ C * h t ^ r
  finite : ∀ H : ℝ, ∃ N : ℕ, ∀ S : Finset τ, (∀ t ∈ S, h t ≤ H) → S.card ≤ N
  residue : ℕ → τ → ℕ
  res_le : ∀ p t, residue p t ≤ p

def radical (F : ℕ) := ∏ p ∈ F.primeFactors, p

def repeats (F : ℕ) := F / radical F

theorem radical_pos (F : ℕ) : 0 < radical F :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem repeats_mul (F : ℕ) : repeats F * radical F = F :=
  Nat.div_mul_cancel F.prod_primeFactors_dvd

namespace Reduced

variable (A : Reduced τ)

def W (t : τ) := A.h t ^ A.r / (radical (A.F t) : ℝ)

def K (t : τ) : ℝ := repeats (A.F t)

theorem h_pos (t : τ) : 0 < A.h t := lt_of_lt_of_le zero_lt_one (A.h_one t)

theorem W_pos (t : τ) : 0 < A.W t :=
  div_pos (pow_pos (A.h_pos t) _) (Nat.cast_pos.mpr (radical_pos _))

theorem K_eq (t : τ) : A.K t = (A.F t : ℝ) / (radical (A.F t) : ℝ) := by
  apply (eq_div_iff (Nat.cast_pos.mpr (radical_pos _) : (0:ℝ) < ↑(radical (A.F t))).ne').mpr
  unfold K
  exact_mod_cast repeats_mul (A.F t)

theorem K_le (t : τ) : A.K t ≤ A.C * A.W t := by
  rw [A.K_eq,W,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (A.growth t) (Nat.cast_nonneg _)

theorem W_le (t : τ) : A.W t ≤ A.h t ^ A.r :=
  div_le_self (pow_nonneg (A.h_pos t).le _) (Nat.one_le_cast.mpr (radical_pos _))

theorem log_W (t : τ) :
    log (A.W t) = A.r * log (A.h t) - log (radical (A.F t) : ℝ) := by
  unfold W
  rw [log_div (pow_pos (A.h_pos t) _).ne' (Nat.cast_pos.mpr (radical_pos _)).ne',log_pow]

end Reduced

end BeyondBox.BranchFactors
