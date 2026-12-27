module

public import BeyondBox.SquareAssembly.Prescribed
public import BeyondBox.CubicWeights.Main
public import BeyondBox.SquareSieve.Main

/-!
# The prescribed-square bounds for the explicit triangular weight
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAssembly

open SquareSieve CubicFourier CubicWeights

variable {hard : Bool} {a : ℕ} {v : PrimePlaces}

/-- The only finite-field data here concern rows of translated cubics
and the contracted and isolated fibres of the gradient. -/
theorem rectangles (G : CubicWeights.Geometry hard) (κ l : ℝ) (h : Margins hard κ l) :
    Rectangles hard κ l :=
  boxes G width_pos width_le h.lo h.hi h.pos h.small (fun e => (h.square e).1)

/-- The uniform error is proved for the same sample function, window
and positive main coefficient as in the field-count application. -/
theorem estimate (G : CubicWeights.Geometry hard) {κ : ℝ}
    (lo : (if hard then 3 / 2 else 5 / 4) < κ)
    (hi : κ < (if hard then 25 / 16 else 3 / 2)) :
    ∃ l : ℝ, 0 < l ∧ ClassEstimate samples (weight (window width)) κ l (width ^ 3) := by
  obtain ⟨l,h⟩ := margins (hard := hard) lo hi
  exact ⟨l,h.pos,(h.family (rectangles G κ l h)).estimate⟩

theorem distinct_parameters (V : RationalTruncation) (pnt : PNT15)
    (ha : a = 1 ∨ a = 3) (g : Presentations true a) (G : CubicWeights.Geometry true)
    (hr : RootRamification v) (tame : TameFormula v.data) :
    Lower (parametersUpTo v a) (55 / 94) :=
  SquareSieve.distinct_parameters V pnt ha (inputs g (rectangles G)) hr.specializations tame

theorem bounds (V : RationalTruncation) (pnt : PNT15)
    (ha : a = 1 ∨ a = 3) (g : Presentations true a) (G : CubicWeights.Geometry true)
    (hr : RootRamification v) (tame : TameFormula v.data)
    (quad : QuadraticTheory v.data) (cyclic : TamePair v.data) :
    Lower NA5 (11 / 564) ∧ Lower quinticDiscs (55 / 188) ∧
      Lower (quadraticBases v a) (55 / 94) :=
  SquareSieve.bounds V pnt ha (inputs g (rectangles G)) hr tame quad cyclic

theorem period_bound (V : RationalTruncation) (pnt : PNT15)
    (ha : a = 1 ∨ a = 3) (g : Presentations false a) (G : CubicWeights.Geometry false)
    (hr : RootRamification v) (tame : TameFormula v.data) :
    Lower NA5 (7 / 360) :=
  SquareSieve.period_bound V pnt ha (inputs g (rectangles G)) hr tame

end BeyondBox.SquareAssembly
