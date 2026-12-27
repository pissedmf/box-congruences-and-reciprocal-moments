module

public import BeyondBox.TwistRank.Spectrum
public import BeyondBox.TwistRank.Support

/-!
# Ordered pairs and projections to selected directions
-/

@[expose] public section

noncomputable section

open Filter Asymptotics Finset
open scoped Classical

namespace BeyondBox.TwistRank

variable {T A D : Type*}

/-- At most two simultaneous signs per parameter suffice for the ordered
pair bound. The parameter estimates here can ignore height restrictions. -/
theorem ordered_pair_bound (S : T → Shape 2)
    (R : ℝ → Finset D) (images : T → ℝ → Finset D)
    (V : T → ℝ → Finset A) (hs : TwistKummer.Supported R images)
    (hcard : ∀ t X, #(images t X) ≤ 2 * #(V t X))
    (hv : ∀ t, count (V t) =O[atTop] fun X => X ^ (1 / ((S t).genus + 1 : ℝ))) :
    count R =O[atTop] fun X => X ^ (1 / 3 : ℝ) := by
  refine support_bound (by norm_num) R images hs ?_
  intro t
  have hle : 1 / ((S t).genus + 1 : ℝ) ≤ 1 / 3 := by
    have ht : (2 : ℝ) ≤ (S t).genus := by exact_mod_cast (S t).rank_le
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine IsBigO.trans (IsBigO.of_norm_le ?_) (((hv t).trans (power_mono hle)).const_mul_left 2)
  intro X
  rw [Real.norm_eq_abs, abs_of_nonneg (count_nonneg _ _)]
  unfold count
  exact_mod_cast hcard t X

theorem ordered_pair_projection {D' : Type*} (R : ℝ → Finset D) (U : ℝ → Finset D')
    (hR : count R =O[atTop] fun X => X ^ (1/3 : ℝ))
    (hU : ∀ᶠ X : ℝ in atTop, #(U X) ≤ #(R X)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, (#(U X) : ℝ) ≤ K * X ^ (1/3 : ℝ) := by
  obtain ⟨K,hK,h⟩ := hR.exists_pos
  refine ⟨K,hK,?_⟩
  filter_upwards [h.bound, hU, eventually_ge_atTop (0 : ℝ)] with X hx hu hx0
  rw [Real.norm_eq_abs, abs_of_nonneg (count_nonneg _ _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
  exact le_trans (Nat.cast_le.mpr hu) hx

end BeyondBox.TwistRank
