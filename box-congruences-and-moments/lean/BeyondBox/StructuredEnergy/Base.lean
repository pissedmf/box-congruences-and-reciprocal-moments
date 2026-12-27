module

public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Row and energy data for structured inputs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {ι κ K : Type*}

/-- The elements in a single fibre. -/
def fibre [DecidableEq κ] (S : Finset ι) (f : ι → κ) (t : κ) : Finset ι :=
  S.filter fun x => f x = t

/-- The ordered collision set of any map on a finite domain. -/
def collisions [DecidableEq κ] (S : Finset ι) (f : ι → κ) : Finset (ι × ι) :=
  (S ×ˢ S).filter fun w => f w.1 = f w.2

variable [Field K] [DecidableEq K]

/-- Difference set stripped of zero. -/
def diff (A : Finset K) : Finset K := (A - A).erase 0

/-- Auxiliary energy for shifted powers and leading coefficients. -/
def aux (e : ℕ) (L : K → K) (D U : Finset K) : ℕ :=
  (collisions (D ×ˢ U) (fun w => w.1 ^ e * L w.2)).card

def outputs (A B : Finset K) (f : K → K → K) :=
  collisions (A ×ˢ B) (fun w => f w.1 w.2)

def row (A : Finset K) (f : K → K → K) (y z : K) :=
  (A ×ˢ A).filter fun w => f w.1 y = f w.2 z

/-- A line is encoded by its slope and intercept. -/
def onLine (ℓ w : K × K) : Prop := w.2 = ℓ.1 * w.1 + ℓ.2

/-- Off a bounded number of affine lines there are at most R points. -/
def Cover (P : Finset (K × K)) (e : ℕ) (a b : K) (R : ℝ) : Prop :=
  ∃ T : Finset (K × K), T.card ≤ e ∧
    (∀ ℓ ∈ T, ℓ.1 ≠ 0 ∧ ℓ.1 ^ e * b = a) ∧
    ((P.filter fun w => ∀ ℓ ∈ T, ¬ onLine ℓ w).card : ℝ) ≤ R

/-- Regular rows have bounded fibres. -/
structure Regular (A B U : Finset K) (f : K → K → K) (d e : ℕ) : Prop where
  sub : U ⊆ B
  bad : (B \ U).card ≤ d
  fibres : ∀ y ∈ U, ∀ t, (fibre A (fun x => f x y) t).card ≤ e

/-- A uniform estimate for all but b ordered pairs of rows. -/
def RareLines (A U : Finset K) (f : K → K → K) (b : ℕ) (R : ℝ) : Prop :=
  ∃ V : Finset (K × K), V.card ≤ b ∧
    ∀ y ∈ U, ∀ z ∈ U, (y,z) ∉ V → ((row A f y z).card : ℝ) ≤ R

/-- Mixed multiplicative energy hypothesis on one input. -/
def Mixed (D : Finset K) (n : ℕ) (M : ℝ) : Prop :=
  ∀ W : Finset K, 0 ∉ W → W.card ≤ n → (D.mulEnergy W : ℝ) ≤ M

end BeyondBox.StructuredEnergy
