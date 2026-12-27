module

public import BeyondBox.CommonFrequency.Persistence

/-!
# Finite tests on rational positive-residue rectangles
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q : ℕ}

def raw (I : Finset ℕ) (R a : ℕ) (v : ZMod q) : Finset (ℕ × ℕ) :=
  ((segmentN R) ×ˢ I).filter fun p => (a : ZMod q) * (p.2 : ZMod q) * v = p.1

def row (I : Finset ℕ) (R a : ℕ) (v : ZMod q) : ℝ := ((raw I R a v).card : ℝ) / R

structure Choice where
  i : ℕ
  n : ℕ
  L : ℕ
  R : ℕ

def Choice.valid (x : Choice) (H r K : ℕ) : Prop :=
  x.i+x.n ≤ H ∧ x.L ≤ H ∧ r ≤ x.R ∧ x.R ≤ K

def V (q : ℕ) [NeZero q] (z a : ℕ) (x : Choice) : ℝ :=
  variance (row (Ioc (z+x.i) (z+x.i+x.n)) x.R a : ZMod q → ℝ) ((x.n : ℝ)/q) x.L

def flagged (q : ℕ) [NeZero q] (z H r K : ℕ) (B : ℝ) : Finset ℕ :=
  (range q).filter fun a => a.Coprime q ∧ ∃ x : Choice, x.valid H r K ∧ B < V q z a x

/-- A thin fixed power interval suffices for the initial rectangle
application. It removes the need to union over dyadic values of K. -/
def lengthTest (q : ℕ) := ⌊(q : ℝ)^(0.645 : ℝ)⌋₊
def minTest (q : ℕ) := ⌊(q : ℝ)^(0.2906 : ℝ)⌋₊
def maxTest (q : ℕ) := ⌊(q : ℝ)^(0.2909 : ℝ)⌋₊

def blacklist (q : ℕ) : Finset ℕ :=
  if h : q = 0 then ∅ else
    have : NeZero q := ⟨h⟩
    flagged q 0 (2*lengthTest q) (minTest q) (maxTest q) ((q : ℝ)^(0.2 : ℝ))


end BeyondBox.CommonFrequency
