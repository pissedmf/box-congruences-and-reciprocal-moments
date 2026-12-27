module

public import BeyondBox.CubicSurface.Surface
public import BeyondBox.SquareAssembly.Main

/-!
# Application of the classical geometry inputs to the prescribed-square bounds
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicSurface

open SquareSieve SquareAssembly

variable {a : ℕ} {v : PrimePlaces}

/-- The arithmetic class estimate, with only the general geometric inputs. -/
theorem estimate (r : CubicRows.Standard) (h : Standard) {κ : ℝ}
    (lo : 3 / 2 < κ) (hi : κ < 25 / 16) :
    ∃ l : ℝ, 0 < l ∧ ClassEstimate samples (weight (CubicWeights.window width)) κ l
      (width ^ 3) :=
  SquareAssembly.estimate (geometry r h) lo hi

theorem distinct_parameters (V : RationalTruncation) (pnt : PNT15)
    (ha : a = 1 ∨ a = 3) (g : Presentations true a)
    (r : CubicRows.Standard) (h : Standard)
    (hr : RootRamification v) (tame : TameFormula v.data) :
    Lower (parametersUpTo v a) (55 / 94) :=
  SquareAssembly.distinct_parameters V pnt ha g (geometry r h) hr tame

theorem bounds (V : RationalTruncation) (pnt : PNT15)
    (ha : a = 1 ∨ a = 3) (g : Presentations true a)
    (r : CubicRows.Standard) (h : Standard)
    (hr : RootRamification v) (tame : TameFormula v.data)
    (quad : QuadraticTheory v.data) (cyclic : TamePair v.data) :
    Lower NA5 (11 / 564) ∧ Lower quinticDiscs (55 / 188) ∧
      Lower (quadraticBases v a) (55 / 94) :=
  SquareAssembly.bounds V pnt ha g (geometry r h) hr tame quad cyclic

theorem period_bound (V : RationalTruncation) (pnt : PNT15)
    (ha : a = 1 ∨ a = 3) (g : Presentations false a) (r : CubicRows.Standard)
    (hr : RootRamification v) (tame : TameFormula v.data) :
    Lower NA5 (7 / 360) :=
  SquareAssembly.period_bound V pnt ha g (period_geometry r) hr tame

end BeyondBox.CubicSurface
