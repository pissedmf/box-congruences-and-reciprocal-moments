module

public import BeyondBox.TwistKummer.Atlas
public import BeyondBox.TwistKummer.Inverse
public import BeyondBox.TwistKummer.Kodaira
public import BoxMoments.Vojta.Specialization

/-!
# Resolved pair models with arithmetic and local metric data
-/

@[expose] public section

noncomputable section

open Finset Filter Real BoxMoments.Geometry BoxMoments.Sections BoxMoments.Birational
open scoped Classical

namespace BeyondBox.TwistKummer.PairModel


variable {Y : FixedPair} {A B : ℤ}

/-- If the pullback ideal is O(-D), choose m at least as large as
each component multiplicity. The correction is the canonical section
of m Dred - D. A compact ratio compares product metrics to the maximum
of the projective generators of the diagonal. -/
structure Principal (R : Section (PointsOf Y))
    (left right : PointsOf Y → Kummer (cubic A B)) where
  m : ℕ
  positive : 0 < m
  correction : Section (PointsOf Y)
  domain : Set (PointsOf Y)
  generic : domain ∈ Y.datum.generic
  generators : Ratio (fun y : domain ↦
    -log (Kummer.distance (left y.val) (right y.val)) +
      arch correction y.val - (m:ℝ) * arch R y.val)

theorem Principal.bound {R : Section (PointsOf Y)}
    {left right : PointsOf Y → Kummer (cubic A B)} (D : Principal R left right) :
    ∃ C : ℝ, ∀ᶠ y in Y.datum.generic,
      -log (Kummer.distance (left y) (right y)) ≤ (D.m:ℝ) * arch R y + C := by
  obtain ⟨C, _, hc⟩ := D.generators.bounded
  obtain ⟨B, _, hb⟩ := BoxMoments.Metrics.Effective.bound_real
    (fun y ↦ (D.correction.effective.positive y).1) D.correction.effective.arch
  refine ⟨C+B, ?_⟩
  filter_upwards [D.generic] with y hy
  have hp : -B ≤ arch D.correction y := neg_le_neg (hb y)
  have h := (abs_le.mp (hc ⟨y, hy⟩)).2
  change -log (Kummer.distance (left y) (right y)) + arch D.correction y -
    (D.m:ℝ) * arch R y ≤ C at h
  change -log (Kummer.distance (left y) (right y)) ≤ (D.m:ℝ) * arch R y + (C+B)
  linarith only [h,hp]

/-- All geometric data on one dominating stratum. The estimate of
Resolution.generic_separation is a consequence of these inputs. -/
structure Model (A B : ℤ) where
  Y : FixedPair
  presentation : BoxMoments.Vojta.Presentation Y
  left : PointsOf Y → Kummer (cubic A B)
  right : PointsOf Y → Kummer (cubic A B)
  logBundle : LogBundle Y
  kodaira : Kodaira logBundle
  inverse : Inverse Y left right
  ideal : Principal logBundle.reduced left right

abbrev pairs := FixedPair.dataOf BoxMoments.Vojta.compatible

def Model.resolve (M : Model A B) :
    Resolution pairs (@projectHeight (cubic A B)) Kummer.distance := by
  let L := M.inverse.bound.choose
  let b := M.inverse.bound.choose_spec.choose
  let c := M.ideal.bound.choose
  let d := M.logBundle.decomposition.choose
  let C := max 0 (max b (max c d))
  have hb : b ≤ C := le_max_of_le_right (le_max_left b (max c d))
  have hc : c ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left c d))
  have hd : d ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_right c d))
  refine {
    Y := M.Y.datum
    allowed := ⟨M.Y, ⟨M.presentation⟩, rfl⟩
    left := M.left
    right := M.right
    canonical := fun y ↦ total (M.logBundle.canonical y)
    reduced := arch M.logBundle.reduced
    diagonal := fun y ↦ -log (Kummer.distance (M.left y) (M.right y))
    m := M.ideal.m
    A := L
    D := C
    multiplicity := by exact_mod_cast M.ideal.positive
    degree := M.inverse.bound.choose_spec.choose_spec.1
    lower := M.kodaira.lower
    inverse := ?_
    local_height := ?_
    divisor := ?_
    decomposition := ?_ }
  · filter_upwards [M.inverse.bound.choose_spec.choose_spec.2] with y h
    exact h.trans (add_le_add le_rfl hb)
  · filter_upwards with y
    exact le_add_of_nonneg_right (le_max_left _ _)
  · filter_upwards [M.ideal.bound.choose_spec] with y h
    exact h.trans (add_le_add le_rfl hc)
  · filter_upwards with y
    exact (M.logBundle.decomposition.choose_spec y).trans (add_le_add le_rfl hd)

end BeyondBox.TwistKummer.PairModel
