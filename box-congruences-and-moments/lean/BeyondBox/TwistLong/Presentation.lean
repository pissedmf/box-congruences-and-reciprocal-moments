module

public import BeyondBox.TwistLong.Base
public import BeyondBox.TwistCensus.Degrees
public import BeyondBox.TwistCensus.Coordinates
public import BeyondBox.RadicalBound.Application
public import BeyondBox.TwistKummer.Main

/-!
# The signed quartic as the degree-four binary argument family
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLong

open BeyondBox.TwistFrames BeyondBox.TwistAsymptotic
open BeyondBox.GranvilleTwists OAI.NumberTheory.Vojta

def polynomial (A B : ℤ) : Polynomial ℤ := Polynomial.X ^ 3 +
  Polynomial.C A * Polynomial.X + Polynomial.C B

theorem polynomial_map (A B : ℤ) :
    (polynomial A B).map (Int.castRingHom ℚ) = branchPoly A B := by
  simp [polynomial, branchPoly]

theorem degree (A B : ℤ) : (polynomial A B).natDegree = 3 := by
  have h : ((polynomial A B).map (Int.castRingHom ℚ)).natDegree = (polynomial A B).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) _
  rw [polynomial_map, branch_degree] at h
  exact h.symm

theorem padded (A B : ℤ) : (polynomial A B).natDegree ≤ 4 := by rw [degree]; decide

/-- The line and diagonal geometric data of the synthesis radical theorem. -/
abbrev Presentation (A B : ℤ) := RadicalBound.BinaryPresentation (polynomial A B) (padded A B)

abbrev Arg (A B : ℤ) := RArg (polynomial A B) 4

def value (A B : ℤ) : Arg A B → ℤ := rValue (polynomial A B) 4

theorem binary_at (A B : ℤ) (x : ℚ) :
    GranvilleTwists.binary (polynomial A B) 4 (some x) = rawQ A B x := by
  apply Int.cast_injective (α := ℚ)
  rw [binary_eval _ (padded _ _), polynomial_map, rawQ_homogeneous, mul_comm]
  simp [branchPoly, cubic]

variable {A B : ℤ}

def models (hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (P : Presentation A B) :
    RadicalBound.BinaryModels (polynomial A B) 4 := by
  have hs : Squarefree ((polynomial A B).map (Int.castRingHom ℚ)) := by
    rw [polynomial_map]
    exact (TwistCensus.separable_branch hd).squarefree
  exact P.models (RadicalBound.binary_degree (RadicalBound.complex_separable hs)
    (padded A B) (by rw [degree]))

def multiplier (A B : ℤ) (x : Arg A B) : ℕ := TwistAsymptotic.squarePart |value A B x|

theorem argument_box (hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (P : Presentation A B)
    (v : TruncatedHeightInequality) :
    TwistKummer.BoxBound rHeight (fun x : Arg A B => (multiplier A B x : ℝ)) := by
  have hsplit (x : Arg A B) : ∃ d : ℕ, (value A B x).natAbs = d * multiplier A B x ^ 2 := by
    obtain ⟨_, d, _, he⟩ := part_split (show value A B x ≠ 0 from x.property)
    exact ⟨d, he⟩
  choose k hk using hsplit
  exact (TwistKummer.square_estimates (k := k) (m := multiplier A B)
    (models hd P) (RadicalBound.rGrowth _ (padded A B)) v hk).1

end BeyondBox.TwistLong
