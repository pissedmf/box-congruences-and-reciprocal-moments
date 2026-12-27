module

public import BeyondBox.SphereBands.Uniform

/-!
# Evaluating the divisorial factors in a chart of the principalization
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands


variable {d k M t : ℕ} {m : Measurement d M} {X : Fin t → Fin d → ℤ}
    {w : Parameters k M} {R hF C : ℝ} {p₀ : Fin t} {A : Atlas k t}

/-- The arithmetic lift in a chart avoiding the supports. Each normalized
incidence generator factors into the common equation and a regular
function. The finite-place expression is the relative height contribution. -/
structure AtlasPoint (A : Atlas k t) (m : Measurement d M) (R : ℝ)
    (X : Fin t → Fin d → ℤ) (w : Parameters k M) (p₀ : Fin t) (hF : ℝ) where
  index : Fin A.size
  point : Fin (A.chart index).dim → ℝ
  inside : point ∈ (A.chart index).domain
  off : ∀ i, 0 < (A.chart index).radius point i
  incidence : ∀ i, normalizedDifference m R X w p₀ i =
    |(A.chart index).residual point i| *
      ∏ j, (A.chart index).radius point j ^ (A.chart index).e j
  places : ℕ
  tower : Fin places → Tower d
  weight : Fin places → ℝ
  good : ∀ i, 0 ≤ weight i
  discrepancy :
    hF = -Real.log ((A.chart index).factor point *
      ∏ j, (A.chart index).radius point j ^ (A.chart index).f j) +
        ∑ p, ((tower p).order : ℝ) * weight p

namespace AtlasPoint

variable (P : AtlasPoint A m R X w p₀ hF)

theorem factor :
    projectedGap m R X w p₀ = ‖(A.chart P.index).residual P.point‖ *
      ∏ j, (A.chart P.index).radius P.point j ^ (A.chart P.index).e j :=
  maximum_factor (prod_pos fun j _ => pow_pos (P.off j) _) _ P.incidence

include P in
theorem positive : 0 < projectedGap m R X w p₀ := by
  rw [P.factor]
  exact mul_pos (norm_pos_iff.mpr ((A.chart P.index).free P.point P.inside))
    (prod_pos fun j _ => pow_pos (P.off j) _)

def metrics (h : ∀ i, (A.chart i).Bounded C) :
    PrincipalMetrics d k t (projectedGap m R X w p₀) hF C where
  n := (A.chart P.index).n
  e := (A.chart P.index).e
  f := (A.chart P.index).f
  radius := (A.chart P.index).radius P.point
  positive := P.off
  small := (A.chart P.index).small _ P.inside
  raw := (A.chart P.index).raw
  U := ‖(A.chart P.index).residual P.point‖
  V := (A.chart P.index).factor P.point
  unitE := CompactChart.unit_bounds
    (norm_pos_iff.mpr ((A.chart P.index).free P.point P.inside))
    (h _ _ P.inside).1
  unitF := CompactChart.unit_bounds ((A.chart P.index).positive P.point P.inside)
    (h _ _ P.inside).2
  places := P.places
  tower := P.tower
  weight := P.weight
  good := P.good
  incidence := P.factor
  discrepancy := P.discrepancy

end AtlasPoint

end BeyondBox.SphereBands
