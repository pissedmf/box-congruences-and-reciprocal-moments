module

public import BeyondBox.CubicSurface.Main
public import BeyondBox.FieldProducts.Combined

/-!
# Many independent unramified extensions from the prescribed-square sieve
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Classical

namespace BeyondBox.FieldConsequences

open FieldProducts SquareSieve SquareAssembly

/-- A single congruence class supplies suitable totally real fields.
The sign of the final quadratic base can then be chosen independently.
The parameter lower bound is produced by the translated cubic argument. -/
theorem many_extensions {a : ℕ} {w : PrimePlaces} (v : LocalTheory)
    (V : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
    (pnt : PNT15) (ha : a = 1 ∨ a = 3) (g : Presentations true a)
    (rows : CubicRows.Standard) (surface : CubicSurface.Standard)
    (ram : RootRamification w) (tame : TameFormula w.data)
    (agree : v.Compatible w) (positive : Bool) {c r : ℝ}
    (hc : 0 < c) (hcb : c < 55 / 94) (hr : r < 55 / 94 - c) :
    ∀ᶠ X : ℝ in atTop, X ^ r ≤ manyCount positive (c * log X / log (log X)) X := by
  have supply := CubicSurface.distinct_parameters (rational_of_upstream V)
    pnt ha g rows surface ram tame
  exact v.independent_combined agree supply positive hc hcb hr

end BeyondBox.FieldConsequences
