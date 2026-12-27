module

public import BeyondBox.ApproxPath.Finite
public import BeyondBox.ApproxPath.Four
public import BeyondBox.DigitPath.Length
public import Mathlib.Data.Nat.Pairing
public import BeyondBox.DigitPath.Count

/-!
# Integer programs for the two explicit coefficients

All definitions here are in a computable section. Real profile fields are omitted
and the tests and searches use integers and rational numbers.
-/

@[expose] public section

open Finset BeyondBox.MultiplierMoment BeyondBox.DigitPath

namespace BeyondBox.ApproxPath.Program

def lengths (q e d : ℕ) := (Icc 1 (q^3)).filter fun x : ℕ => q^e ≤ x^d

def listUnits (q a b g c d : ℕ) : Finset ℕ :=
  let H := lengths q a d
  let L := lengths q b d
  let S := (units q).filter fun i : ℕ =>
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ L,
      (Recipe.predQ q x y z)^d < |Recipe.errorQ q i x y z|^d * (q:ℚ)^g
  if S.card^d ≤ q^c then S else ∅

def shifts (T : ℕ) := Icc (-(T:ℤ)) (T:ℤ)

def check (q a b g c d T e f : ℕ) : Ticket where
  depth := (T+1)*q
  test := fun u => decide (∃ i ∈ (listUnits q a b g c d) ×ˢ
    (shifts T ×ˢ shifts (T+3)), i.2.1 ≠ 0 ∧
    |((i.2.1:ℚ)*u - (i.1:ℚ)/q - i.2.2)/2|^f * (q:ℚ)^e ≤ 1)

def coefficientCost (K T : ℕ) := 12*K*((2*T+1)*(2*(T+3)+1))

def table (c d : ℕ → ℕ) (tests : ℕ → ℕ → Ticket) (i : ℕ × ℕ) : Ticket :=
  tests i.1 (boundary (c i.1) (d i.1) i.1 i.1 + 1 + i.2)

def slots (c d : ℕ → ℕ) (m : ℕ) :=
  (range m).biUnion fun n => (range (boundary (c n) (d n) n m)).image (fun k => (n,k))

def rule (A : Law) (c d : ℕ → ℕ) (tests : ℕ → ℕ → Ticket) : ℕ → ℕ :=
  A.select (table c d tests) (slots c d)

def allTests (n q : ℕ) : Ticket :=
  let k := n.unpair.1
  check q (5*(k+4)+10) 10 1 (10*k+20) (10*(k+4)) (n.unpair.2+4) (2*k+7) (k+4)

def fixedTests (_ q : ℕ) : Ticket := check q 613 226 1 554 1000 4 399 200

/-- The fixed-alphabet digit sequence has no oracle argument. -/
def digits4 : ℕ → ℕ :=
  rule Four.law (fun _ => coefficientCost 50 4) (fun _ => 500) fixedTests

/-- A rational number approximating the four-digit coefficient. -/
def approx4 (m : ℕ) : ℚ := rat digits4 (m+1)

end BeyondBox.ApproxPath.Program
