module

public import BeyondBox.TwistProjection.Row

/-!
# Projection of Kummer pairs into the one-point multiplicity theorem
-/

@[expose] public section

noncomputable section

open Filter Finset OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.TwistProjection

open TwistAsymptotic

variable {A B : ℤ} {h : 4*A^3+27*B^2 ≠ 0} {α : ℝ}

/-- Fixed geometric Kummer and uncut parameter inputs, plus integral
free coordinates on each positive twist and the canonical multiplication
law. The choices are uniform in the moving cutoff X. -/
structure PairData (h : 4*A^3+27*B^2 ≠ 0) (_α : ℝ) where
  geometry : TwistKummer.Inputs TwistKummer.compatiblePairs h Unit
  windows : TruncatedHeightInequality → ∀ t : Families h, Nonempty (Uncut t)
  group : ∀ d : ℕ, 0 < d → Squarefree d → ∃ D : Coordinates h d, D.Quadratic

namespace PairData

variable (D : PairData h α)

include D in
theorem row_cases (ha : 0 < α) :
    PairCases A B (canonicalHeight A B) (canonicalC A B) (1/8+α) (branchCount A B)
      (charged h (1/8+α)) := by
  obtain ⟨D₀,hD⟩ := branch_threshold h
  refine ⟨D₀,Eventually.of_forall ?_⟩
  intro X d hd hlarge hs
  obtain ⟨hp,_,hf⟩ := positiveTwists_mem.mp hd
  obtain ⟨C,hq⟩ := D.group d hp hf
  exact C.dichotomy hd (by positivity) hq (hD d hf hlarge) hs

include D in
theorem input (v : TruncatedHeightInequality) (ha : 0 < α) : PairInput A B α := by
  refine ⟨_,TwistKummer.tuples h Unit true (1/8+α),charged h (1/8+α),D.row_cases ha,?_,?_⟩
  · exact estimate D.geometry v (by positivity) (D.windows v)
  · exact Eventually.of_forall (charged_le h _)

end PairData
end BeyondBox.TwistProjection
