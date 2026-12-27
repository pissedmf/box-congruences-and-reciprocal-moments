module

public import BeyondBox.TwistKummer.Main
public import BeyondBox.TwistRank.Pairs
public import BeyondBox.TwistParameters.Reduction

/-!
# The ordered pair estimate from the uncut parameter windows
-/

@[expose] public section

noncomputable section

open Finset Filter Asymptotics OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.TwistProjection

open TwistKummer GranvilleTwists

variable {A B : ℤ} {h : 4*A^3 + 27*B^2 ≠ 0} {c : ℝ}

abbrev Families (h : 4*A^3 + 27*B^2 ≠ 0) :=
  Admissible (Geometric.evaluate h) (cubic A B) Unit true

/-- Local and real inputs for the uncut parameter estimate. The list
may include both primitive signs and need only cover all parameters. -/
structure Uncut (t : Families h) where
  V : Type
  height : V → ℝ
  vectors : ℝ → Finset V
  project : V → ℚ
  present : ∀ X, ∀ x : ℚ, let z := t.val.model.binary.value x.num x.den
    z ≠ 0 → |(kernel z : ℝ)| ≤ X → x ∈ (vectors X).image project
  data : TwistParameters.Reduction vectors height (1 / (t.val.genus + 1 : ℝ))

theorem estimate (G : Inputs compatiblePairs h Unit) (v : TruncatedHeightInequality)
    (hc : 0 < c) (W : ∀ t : Families h, Nonempty (Uncut t)) :
    TwistRank.count (tuples h Unit true c) =O[atTop] fun X => X ^ (1/3 : ℝ) := by
  refine TwistRank.support_bound (by norm_num) _ _ (fixed_pairs G v true hc) ?_
  intro t
  obtain ⟨D⟩ := W t
  obtain ⟨E⟩ := D.data.windows
  have hg : 2 ≤ t.val.genus := by simpa using t.property.2.1
  have hr : (2 : ℝ) ≤ t.val.genus := by exact_mod_cast hg
  have he : 1 / (t.val.genus + 1 : ℝ) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hm : TwistRank.Law (1 / (t.val.genus + 1 : ℝ)) (TwistRank.count D.vectors) :=
    TwistRank.law_iff.mpr E.law
  refine IsBigO.trans (IsBigO.of_norm_le ?_)
    ((hm.bound.trans (TwistRank.power_mono he)).const_mul_left 2)
  intro X
  rw [Real.norm_eq_abs,abs_of_nonneg (TwistRank.count_nonneg _ _)]
  have hp := parameter_bound t (Duplication.canonical_comparison h) c X _ (D.present X)
  have hl : #((tuples h Unit true c X).filter (Uses t)) ≤ 2 * #(D.vectors X) :=
    hp.trans (Nat.mul_le_mul_left 2 card_image_le)
  unfold TwistRank.count
  exact_mod_cast hl

/-- The first slot of the tuple records the direction being charged. -/
def projection (p : Points (cubic A B) Unit) : (ℕ × ℚ) × ℚ :=
  ((p.d.natAbs,p.x none),p.x (some ()))

def charged (h : 4*A^3 + 27*B^2 ≠ 0) (c X : ℝ) :=
  (tuples h Unit true c X).image projection

theorem charged_le (h : 4*A^3 + 27*B^2 ≠ 0) (c X : ℝ) :
    #(charged h c X) ≤ #(tuples h Unit true c X) := card_image_le

end BeyondBox.TwistProjection
