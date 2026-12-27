module

public import BeyondBox.TwistDirections.Profiles
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Cubic factor assignments and exact local masses
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open BeyondBox.TwistDirections

inductive State (n : ℕ)
  | off
  | on (factor : Fin (n+1)) (power : ℕ)
  deriving DecidableEq

variable {n : ℕ} {S : Finset ℕ}

instance : Zero (State n) := ⟨State.off⟩

def State.i : State n → Fin (n+1)
  | off => 0
  | on j _ => j

def State.h : State n → ℕ
  | off => 0
  | on _ k => k+1

@[simp] theorem State.h_zero : (0 : State n).h = 0 := rfl
@[simp] theorem State.i_zero : (0 : State n).i = 0 := rfl
@[simp] theorem State.h_on (j : Fin (n+1)) (k : ℕ) : (State.on j k).h = k+1 := rfl
@[simp] theorem State.i_on (j : Fin (n+1)) (k : ℕ) : (State.on j k).i = j := rfl

theorem State.h_pos {x : State n} (h : x ≠ 0) : 0 < x.h := by
  cases x with
  | off => exact False.elim (h rfl)
  | on _ _ => exact Nat.succ_pos _

def Valid (S : Finset ℕ) (p : ℕ) (x : State n) : Prop :=
  p.Prime ∧ (p ∈ S → x.i = 0)

/-- A profile records the full power at each prime. At the finite set S
there is no factor choice, so the index is fixed to zero. -/
abbrev P (n : ℕ) (S : Finset ℕ) :=
  {v : ℕ →₀ State n // ∀ p ∈ v.support, Valid S p (v p)}

def m0 (q : P n S) : ℕ :=
  ∏ p ∈ q.val.support, if p ∈ S then p^(q.val p).h else 1

def mi (q : P n S) (i : Fin (n+1)) : ℕ :=
  ∏ p ∈ q.val.support, if p ∉ S ∧ (q.val p).i = i then p^(q.val p).h else 1

def m (q : P n S) : ℕ := modulus mi m0 q

/-- The input R p h counts the roots at modulus p^(2h) for h positive.
At a good prime the lifts are counted by factor. -/
def rootCount (S : Finset ℕ) (r : ℕ → Fin (n+1) → ℕ) (R : ℕ → ℕ → ℕ)
    (p h : ℕ) : ℕ := if p ∈ S then R p h else ∑ i, r p i

variable (r : ℕ → Fin (n+1) → ℕ) (R : ℕ → ℕ → ℕ)

def density (S : Finset ℕ) (p h : ℕ) : ℝ :=
  if h = 0 then 1 - ((p:ℝ)^2)⁻¹ else
    (1-(p:ℝ)⁻¹) * ((p:ℝ)^(2*h))⁻¹ * rootCount S r R p h

def z0 (S : Finset ℕ) (p : ℕ) : ℝ :=
  if p.Prime then density r R S p 0 - density r R S p 1 else 1

def localB (S : Finset ℕ) (p : ℕ) (x : State n) : ℝ :=
  if x = 0 then 1 else
    (↑(if p ∈ S then R p x.h else r p x.i) : ℝ) / (p:ℝ)^x.h

def localExact (S : Finset ℕ) (p : ℕ) (x : State n) : ℝ :=
  if p ∈ S then
    (p:ℝ)^x.h * (density r R S p x.h - density r R S p (x.h+1))
  else (1-(p:ℝ)⁻¹) * (1-((p:ℝ)^2)⁻¹) * localB r R S p x

def localA (S : Finset ℕ) (p : ℕ) (x : State n) : ℝ :=
  if x = 0 then 1 else localExact r R S p x / z0 r R S p

def b (q : P n S) : ℝ :=
  ∏ p ∈ q.val.support, localB r R S p (q.val p)

def a (q : P n S) : ℝ :=
  (∏' p, z0 r R S p) * ∏ p ∈ q.val.support, localA r R S p (q.val p)

end BeyondBox.TwistEuler
