module

public import BeyondBox.SphereBands.Dense
public import BeyondBox.SphereBands.Coordinates
public import BeyondBox.SphereBands.Metrics
public import BoxMoments.Vojta.Specialization

/-!
# The fixed-pair input and the projected height comparison
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.SphereBands

variable {d k M t : ℕ} {m : Measurement d M} {T : Set (Normals k M)}

/-- The bridge requires an ample error line in addition to the earlier
library's bigness and Weil metric data. -/
def AmplePresentation (Y : FixedPair) : Prop :=
  ∃ P : BoxMoments.Vojta.Presentation Y, OAI.NumberTheory.Vojta.Ample P.A

/-- Version (V) for those actual fixed pairs which have the empty
boundary, no contacts and a compatible geometric presentation. -/
def EmptyBoundaryV : Prop :=
  ∀ Y : FixedPair, Y.D = ∅ → (∀ x, Y.contacts x = ∅) →
    AmplePresentation Y → Y.inequality

theorem empty_of_upstream (v : OAI.NumberTheory.Vojta.TruncatedHeightInequality) :
    EmptyBoundaryV := by
  rintro Y _ _ ⟨P, _⟩
  exact BoxMoments.Vojta.specialize v Y P

/-- Arithmetic and chart data of a lift. The two height relations compare
actual Weil representatives with the coordinates on the chosen chart.
The integer representatives need not be primitive. -/
structure Lift (Y : FixedPair) (m : Measurement d M) (I : Inverse d k M t)
    (C R : ℝ) (X : Fin t → Fin d → ℤ) (w : Parameters k M) where
  y : InteriorPoint Y.π Y.D
  hF : ℝ
  gap : ℝ
  detector : Gap m R X w gap
  metrics : LocalMetrics d (k*(t-1)) gap hF C
  ample : |Y.hA y - I.height X w| ≤ C
  canonical :
    |Y.hKD y - (hF + (canonicalDegree d t : ℝ) * tupleHeight X - M * normalHeight w)| ≤ C

/-- External geometric construction with a chart on the inverse graph,
and pullback of proper closed subsets away from the rational inverse's
indeterminacy. No common principal open or height distortion factor
has to be supplied. -/
structure Resolution (t : ℕ) (m : Measurement d M) (T : Set (Normals k M)) where
  Y : FixedPair
  empty : Y.D = ∅
  contacts : ∀ x, Y.contacts x = ∅
  compatible : AmplePresentation Y
  inverse : Inverse d k M t
  C : ℝ
  chart : ProductForm d k M t
  graph : (Fin t → Fin d → ℤ) → Parameters k M → InteriorPoint Y.π Y.D → Prop
  lift : ∀ (R L U : ℝ) (X : Fin t → Fin d → ℤ) (w : Parameters k M),
    1 ≤ R → Common R X → Admissible T w L U → chart.value X w ≠ 0 →
      ∃ P : Lift Y m inverse C R X w, graph X w P.y
  pullback : ∀ Z : Set Y.X, IsClosed Z → Z ≠ Set.univ →
    ∃ F : ProductForm d k M t, ∀ X w y, graph X w y → Y.point y ∈ Z → F.value X w = 0

def ResolutionFamily (m : Measurement d M) (T : Set (Normals k M)) : Prop :=
  ∀ t : ℕ, 3 ≤ t → Nonempty (Resolution t m T)

theorem Lift.upper {Y : FixedPair} {B C R U C₀ : ℝ} {I : Inverse d k M t}
    {X : Fin t → Fin d → ℤ} {w : Parameters k M} {η : ℚ}
    (P : Lift Y m I C R X w) (hd : d = k+2)
    (hη : 0 < (η : ℝ)) (hηB : (η : ℝ)*B ≤ 1)
    (hR : 1 ≤ R) (hU : 1 ≤ U) (hx : Common R X) (hw : ∀ j i, |(w (j,i) : ℝ)| ≤ U)
    (hi : I.height X w ≤ B * (Real.log R + k * Real.log U) + B)
    (hv : Y.hKD P.y ≤ (η : ℝ)*Y.hA P.y + C₀) :
    P.hF ≤ ((k : ℝ)*t+3) * Real.log R + ((M : ℝ)+1)*k * Real.log U +
      (C₀ + (η : ℝ)*(B+C) + C) := by
  have hu := normal_bound hU hw
  have hlog : 0 ≤ Real.log R + k * Real.log U :=
    add_nonneg (Real.log_nonneg hR) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hU))
  have ha : (η : ℝ) * Y.hA P.y ≤ Real.log R + k * Real.log U + (η : ℝ)*(B+C) := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp P.ample).2 hη.le,
      mul_le_mul_of_nonneg_left hi hη.le, mul_le_mul_of_nonneg_right hηB hlog]
  have hx' := mul_le_mul_of_nonneg_left (tuple_bound hR hx)
    (show 0 ≤ (k : ℝ)*t + 2 by positivity)
  have hw' := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) M)
  have hc := (abs_le.mp P.canonical).1
  rw [adjunction hd] at hc
  push_cast at hc
  linarith only [ha, hx', hw', hc, hv]

theorem cast_count (hk : 1 ≤ k) (ht : 3 ≤ t) :
    ((k*(t-1)-1 : ℕ) : ℝ) = (k : ℝ)*((t : ℝ)-1)-1 := by
  have ht' : 1 ≤ t-1 := by omega
  have hm : 1 ≤ k*(t-1) := one_le_mul_of_one_le_of_one_le hk ht'
  rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]

/-- Height comparison outside the exceptional set. This is where (V) is
used. The exceptional form and every error constant precede the radius. -/
theorem height_comparison (hd : d = k+2) (hk : 1 ≤ k) (v : EmptyBoundaryV)
    (h : ResolutionFamily m T) : HeightComparison m T := by
  intro t ht
  obtain ⟨A⟩ := h t ht
  obtain ⟨B, hb, hI⟩ := A.inverse.bound hk
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn (show 0 < 1/B by positivity)
  have hηB := ((lt_div_iff₀ hb).mp hη').le
  have hv := v A.Y A.empty A.contacts A.compatible
  obtain ⟨Z, hZ, hp, C₀, hv'⟩ := hv η (by exact_mod_cast hη)
  obtain ⟨F, hF⟩ := A.pullback Z hZ hp
  let r := ((k*(t-1)-1 : ℕ) : ℝ)
  refine ⟨A.chart.product F, C₀ + (η : ℝ)*(B+A.C) + A.C + (r+1)*A.C, ?_⟩
  intro R L U Δ X w hR _ hX hw hΔ hn
  rw [ProductForm.product_value, mul_ne_zero_iff] at hn
  obtain ⟨P, hP⟩ := A.lift R L U X w hR hX hw hn.1
  have hv'' := hv' P.y (fun he => hn.2 (hF _ _ _ hP he))
  rw [FixedPair.count, A.contacts, sum_empty, zero_add] at hv''
  have hu := P.upper hd hη hηB hR hw.height hX hw.upper
    (hI R U X w hR hw.height hX hw.upper) hv''
  have hl := P.metrics.lower hd
  have hgap := P.detector.upper (zero_lt_one.trans_le hR) hw hΔ
  have hlog := neg_le_neg (Real.log_le_log P.detector.positive hgap)
  rw [← cast_count hk ht]
  apply (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
  unfold r
  linarith only [hu, hl]

end BeyondBox.SphereBands
