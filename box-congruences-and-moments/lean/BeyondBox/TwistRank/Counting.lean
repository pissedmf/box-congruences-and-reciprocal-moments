module

public import BeyondBox.TwistRank.Kummer
public import BeyondBox.TwistRank.Specialize
public import BeyondBox.TwistRank.Boundary
public import BeyondBox.TwistRank.Restriction
public import BeyondBox.TwistParameters.Main

/-!
# The general rank law on actual signed squarefree twists
-/

@[expose] public section

noncomputable section

open Finset Filter Asymptotics BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.TwistRank

variable {T E K A Z : Type*} [AddCommGroup E] {r n : ℕ} {pos : Bool} {c : ℝ}
  {pairs : Datum → Prop} {H : Heights E} {f : Cubic}

/-- Individual local density, discrepancy, bracket and tail inputs. -/
def Windows (L : Atlas T K A Z r) (c : ℝ) : Prop :=
  ∀ s : Finset T, ∀ j ∈ s.image (L.tag c),
    Nonempty (TwistParameters.ParameterData (L.vectors c s j) (L.chart j.1).height j.2)

theorem Windows.estimates {L : Atlas T K A Z r} (W : Windows L c) : L.Estimates c := by
  intro s j hj
  obtain ⟨idx⟩ := W s j hj
  obtain ⟨δ,hδ,h⟩ := idx.high (j.2/4) (div_pos idx.exponent (by norm_num))
  exact ⟨law_iff.mpr idx.law,j.2-δ,sub_lt_self _ hδ,h⟩

/-- External geometry and the local analytic data. K and A represent
the classes and primitive vectors. All constants in this type can depend
on the fixed curve, rank and cutoff. -/
structure RankData (pairs : Datum → Prop) (H : Heights E) (f : Cubic)
    (n : ℕ) (pos : Bool) (c : ℝ) where
  K : Type
  A : Type
  atlas : Atlas (Model f (n+1) pos) K A ℤ (n+1)
  shape : atlas.shape = modelShape f (n+1) pos
  geometry : TwistKummer.Geometry pairs f.shortA f.shortB (Fin n) (H.evaluation f)
  comparison : TwistKummer.HeightComparison f.shortA f.shortB (H.short f).canonical
  transport : Transport H c atlas
  specialization : ∀ m, Specialization H m c (atlas.chart (atlas.key m)).twist (atlas.test m)
  surfaces : Comparisons pairs atlas
  local_data : Truncated pairs → Windows atlas c

namespace RankData

variable [NeZero n] (D : RankData pairs H f n pos c)

include D in
theorem all_ranks (hv : Truncated pairs) (hc : 0 < c) :
    Conclusion (twists H f (n+1) pos c) (beta (modelShape f (n+1) pos) c) := by
  rw [← D.shape]
  exact D.atlas.all_ranks hc _ (D.transport.support D.geometry hv hc D.comparison)
    (specialization_errors _ D.specialization) (D.local_data hv).estimates
    (D.surfaces.collisions hv)

include D in
/-- With a single admissible model the coefficient and the saving are
strictly positive, independently of the selection of exceptional loci. -/
theorem asymptotic (hv : Truncated pairs) (hc : 0 < c)
    (h : Nonempty (Model f (n+1) pos)) :
    let b := beta (modelShape f (n+1) pos) c
    ∃ a : ℝ, 0 < a ∧ ∃ δ : ℝ, 0 < δ ∧
      (fun X => ((twists H f (n+1) pos c X).card : ℝ) - a * X ^ b) =O[atTop]
        (fun X => X ^ (b - δ)) :=
  law_iff.mp ((D.all_ranks hv hc).positive ((beta_pos_iff _ hc).mpr h))

include D in
theorem upper (hv : Truncated pairs) (hc : 0 < c) :
    count (twists H f (n+1) pos c) =O[atTop]
      fun X => X ^ min (2*c) (1 / ((n+1:ℕ) + 1 : ℝ)) :=
  rank_upper _ hc _ (D.all_ranks hv hc)

include D in
theorem irreducible {k : Type*} [Field k] [IsAlgClosed k] [CharP k 2]
    (hv : Truncated pairs) (hc : 0 < c)
    (hB : ∀ t : Model f (n+1) pos, BranchData k (n+1) t.shape.genus) :
    count (twists H f (n+1) pos c) =O[atTop] fun X => X ^ min (2*c)
      (1 / (max (n+1+1) ((3*(n+1)+1)/2) : ℕ) : ℝ) :=
  branch_upper _ hc _ (D.all_ranks hv hc) hB

end RankData
end BeyondBox.TwistRank
