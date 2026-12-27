module

public import BeyondBox.TwistCrossing.Weak
public import BeyondBox.TwistProjection.Main

/-!
# Bounding the projection of independent pairs without parameter windows
-/

@[expose] public section

noncomputable section

open Filter Finset Asymptotics OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.TwistCrossing

open BeyondBox.TwistKummer BeyondBox.TwistProjection BeyondBox.GranvilleTwists
open BeyondBox.RadicalBound

private theorem parameters {g : ℕ} (F : BinaryForm g) (M : Presented F.form (2*g+2))
    (v : TruncatedHeightInequality) (hg : 2 ≤ g) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∃ U : Finset ℚ,
      (U.card : ℝ) ≤ C * X ^ (2 / 5 : ℝ) ∧
      ∀ x : ℚ, let z := F.value x.num x.den
        z ≠ 0 → |(kernel z : ℝ)| ≤ X → x ∈ U := by
  obtain ⟨hp, hd⟩ := (F.model M).estimates F.growth v
  obtain ⟨C, hc, hb⟩ := weak_count F.growth hd hp F.decompose (by omega)
  refine ⟨C, hc, ?_⟩
  intro X hx
  let U : Set F.Sample := {x | (F.twist x : ℝ) ≤ X}
  have hu : U.Finite := finite_of_card_bound (hb X hx)
  let project : F.Sample → ℚ := fun x => x.val.slope
  refine ⟨hu.toFinset.image project,
    (Nat.cast_le.mpr card_image_le).trans (hb X hx hu.toFinset ?_), ?_⟩
  · intro x h
    exact hu.mem_toFinset.mp h
  · intro x z hz hX
    let y : F.Sample := ⟨⟨x.num, x.den⟩, x.isCoprime_num_den, hz⟩
    refine mem_image.mpr ⟨y, hu.mem_toFinset.mpr ?_, ?_⟩
    · change ((kernel z).natAbs : ℝ) ≤ X
      rwa [Pair.abs_cast]
    · change (x.num : ℚ) / (x.den : ℤ) = x
      rw [Int.cast_natCast, Rat.num_div_den]

variable {A B : ℤ} {h : 4*A^3+27*B^2 ≠ 0}

abbrev CoverModels (h : 4*A^3+27*B^2 ≠ 0) :=
  ∀ t : Families h,
    Presented t.val.model.binary.form (2*t.val.genus + 2)

theorem weak_projection (G : Inputs compatiblePairs h Unit)
    (M : CoverModels h) (v : TruncatedHeightInequality)
    {c : ℝ} (hc : 0 < c) :
    TwistRank.count (tuples h Unit true c) =O[atTop] fun X => X ^ (2/5 : ℝ) := by
  refine TwistRank.support_bound (by norm_num) _ _ (fixed_pairs G v true hc) ?_
  intro t
  have hg : 2 ≤ t.val.genus := by simpa using t.property.2.1
  obtain ⟨C, _, H⟩ := parameters _ (M t) v hg
  refine IsBigO.of_bound (2*C) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hx
  have hx' := zero_lt_one.trans_le hx
  obtain ⟨U, hu, hv⟩ := H X hx
  have hp := parameter_bound t (Duplication.canonical_comparison h) c X U hv
  rw [Real.norm_eq_abs, abs_of_nonneg (TwistRank.count_nonneg _ _),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx' _), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2))
  unfold TwistRank.count
  exact_mod_cast hp

/-- No uncut count is among the data. Each fixed line and blowup
presentation is independent of the height threshold. -/
structure PairGeometry (h : 4*A^3+27*B^2 ≠ 0) where
  geometry : Inputs compatiblePairs h Unit
  models : CoverModels h
  group : ∀ d : ℕ, 0 < d → Squarefree d → ∃ D : Coordinates h d, D.Quadratic

theorem PairGeometry.estimate (D : PairGeometry h) (v : TruncatedHeightInequality)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ᶠ X in atTop, ((charged h c X).card : ℝ) ≤ C * X ^ (2/5 : ℝ) := by
  obtain ⟨C, hp⟩ := (weak_projection D.geometry D.models v hc).bound
  refine ⟨C, ?_⟩
  filter_upwards [hp, eventually_gt_atTop (0:ℝ)] with X hb hx
  rw [Real.norm_eq_abs, abs_of_nonneg (TwistRank.count_nonneg _ _),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _)] at hb
  exact (Nat.cast_le.mpr (charged_le h c X)).trans hb

end BeyondBox.TwistCrossing
