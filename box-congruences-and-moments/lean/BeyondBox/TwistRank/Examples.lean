module

public import BeyondBox.TwistRank.Counting
public import BeyondBox.TwistRank.Rates

/-!
# Positive and signed sharp twist laws
-/

@[expose] public section

noncomputable section

open Filter Asymptotics BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.TwistRank

variable {E J : Type*} [AddCommGroup E] {pairs : Datum → Prop}
  {H : Heights E} {c : ℝ} {pos : Bool}

theorem congruent_law (D : RankData pairs H congruentCurve 1 pos c)
    (hv : Truncated pairs) (hc : 0 < c) :
    Law (min (2*c) (1/3)) (count (twists H congruentCurve 2 pos c)) := by
  have h := D.all_ranks hv hc
  rw [congruent_rate pos hc] at h
  exact h.positive (by positivity)

theorem second_law (D : RankData pairs H secondCurve 1 pos c)
    (G : SquareGeometry J) (hJ : JacobianInput G (modelShape secondCurve 2 pos))
    (hv : Truncated pairs) (hc : 0 < c) :
    Law (min (2*c) (1/4)) (count (twists H secondCurve 2 pos c)) := by
  have h := D.all_ranks hv hc
  rw [second_rate G pos hc hJ] at h
  exact h.positive (by positivity)

theorem long_signed (D : RankData pairs H longCurve 2 false c)
    (hv : Truncated pairs) (hc : 1/2 ≤ c) :
    Law (1/4) (count (twists H longCurve 3 false c)) := by
  have h := D.all_ranks hv (by linarith)
  rw [(long_rate hc).1] at h
  exact h.positive (by norm_num)

theorem long_positive (D : RankData pairs H longCurve.inverse 2 true c)
    (hv : Truncated pairs) (hc : 1/2 ≤ c) :
    Law (1/4) (count (twists H longCurve.inverse 3 true c)) := by
  have h := D.all_ranks hv (by linarith)
  rw [(long_rate hc).2] at h
  exact h.positive (by norm_num)

end BeyondBox.TwistRank
