module

public import BeyondBox.TwistParameters.Transfer

/-!
# The vector law with the local integral as coefficient
-/

@[expose] public section

noncomputable section

open Finset Real Filter Asymptotics
open scoped Classical

namespace BeyondBox.TwistParameters

namespace ParameterData

variable {V : Type*} {accepted : ℝ → Finset V} {height : V → ℝ} {β : ℝ}

/-- Choose the resolution after the growth in the number of cells is fixed. -/
lemma resolution (D : ParameterData accepted height β) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ D.margin ∧ δ ≤ β ∧ δ * (D.κ + 3) ≤ β / 4 := by
  have hm := D.margin_pos
  have hβ := D.exponent
  have hk := D.complexity
  refine ⟨min D.margin (min β (β/4 / (D.κ+3))), by positivity,
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  exact (le_div_iff₀ (by positivity : 0 < D.κ + 3)).mp
    ((min_le_right _ _).trans (min_le_right _ _))

/-- For the count with both signs, the leading coefficient is the sum of
the area integrals on the disjoint local square-part strata. -/
theorem asymptotic (D : ParameterData accepted height β) :
    ∃ η : ℝ, 0 < η ∧
      (fun X : ℝ => ((accepted X).card : ℝ) - D.strata.constant * X ^ β)
        =O[atTop] (fun X => X ^ (β - η)) := by
  obtain ⟨δ, hd, hm, hb, hk⟩ := D.resolution
  obtain ⟨K, hK, htr⟩ := D.squares.truncate D.growth hd hb
  obtain ⟨η, hη, htail⟩ := D.high (δ/4) (by positivity)
  obtain ⟨B, hB, hhi⟩ := isBigO_iff'.mp htail
  let ε := min (δ*D.θ) η
  let R := 8 * D.C^2 + ∑' t, D.strata.cost t
  have hR : 0 ≤ R := add_nonneg (by positivity) (tsum_nonneg fun t =>
    (D.strata.envelope_nonneg t).trans (D.strata.envelope_le t))
  have ht := D.regularity
  have hε : 0 < ε := lt_min (mul_pos hd ht.1) hη
  have he : ε ≤ δ * D.θ := min_le_left _ _
  have he' : ε ≤ δ/4 := by nlinarith [ht.2]
  refine ⟨ε, hε, IsBigO.of_bound (K + R + (D.bad.card : ℝ) + B) ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), D.windows δ hd hm, hhi] with X hx hw hhigh
  obtain ⟨W⟩ := hw
  have hx0 := zero_le_one.trans hx
  have hcount (b : Bool) :
      |((selected W.box D.part (W.pass b)).card : ℝ) - D.strata.constant * X ^ β| ≤
        (K + R) * X ^ (β - ε) := by
    rw [add_mul]
    have hi := htr X hx W.box W.size W.positive W.growth (W.pass b)
    have ho := W.discrepancy hx hd hb D.cost.le ht hk b
    refine (abs_sub_le _ _ _).trans (add_le_add (hi.trans ?_) (ho.trans ?_))
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hK.le
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hR
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg hx0 _)] at hhigh ⊢
  refine (W.compare hcount).trans ?_
  rw [add_mul (K+R+_), add_mul (K+R)]
  apply add_le_add
  · exact add_le_add le_rfl (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_rpow hx (by linarith)))
  · exact hhigh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
      (sub_le_sub_left (show ε ≤ η from min_le_right _ _) _)) hB.le)

theorem law (D : ParameterData accepted height β) :
    ∃ a : ℝ, 0 < a ∧ ∃ η : ℝ, 0 < η ∧
      (fun X : ℝ => ((accepted X).card : ℝ) - a * X ^ β)
        =O[atTop] (fun X => X ^ (β - η)) :=
  ⟨D.strata.constant, D.strata.constant_pos, D.asymptotic⟩

end ParameterData

end BeyondBox.TwistParameters
