module

public import BeyondBox.TwistParameters.Binary
public import BeyondBox.TwistParameters.Accepted
public import BeyondBox.RadicalBound.Source

/-!
# Specialization to primitive binary parameters under the radical models
-/

@[expose] public section

noncomputable section

open Finset Real OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Binary

variable {n : ℕ} {a : ℕ → ℤ} {positive : Bool}

/-- Geometric presentations required for the rational truncated height input. -/
abbrev Models (n : ℕ) (a : ℕ → ℤ) (positive : Bool) :=
  RadicalBound.Models (H (n := n) (a := a) (positive := positive)) F n 2

/-- The arithmetic datum now uses fixed geometric models and the height
inequality, without assuming a separate square-part counting estimate. -/
def conditional (hn : 6 ≤ n) (M : Models n a positive) (v : TruncatedHeightInequality) :
    Arithmetic (Domain n a positive) :=
  arithmetic hn (M.estimates (growth _ _ _) v).2

lemma pointwise (hn : 6 ≤ n) (M : Models n a positive) (v : TruncatedHeightInequality) :
    (conditional hn M v).Pointwise :=
  (M.estimates (growth _ _ _) v).1

theorem high (hn : 6 ≤ n) (M : Models n a positive) (v : TruncatedHeightInequality) :
    TwistKummer.HighTail n (H (n := n) (a := a) (positive := positive))
      (fun u => ((GranvilleTwists.kernel (evaluate n a u.val)).natAbs : ℝ)) :=
  (conditional hn M v).high (pointwise hn M v)

lemma kernel_pos (hn : 6 ≤ n) (M : Models n a true) (v : TruncatedHeightInequality)
    (u : Domain n a true) :
    0 < GranvilleTwists.kernel (evaluate n a u.val) :=
  ((conditional hn M v).sign u).mpr (u.property.2.2 rfl)

end Binary

end BeyondBox.TwistParameters
