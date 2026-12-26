module

public import BeyondBox.Mechanism.Scales

/-!
# Summability above dimension three quarters
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Multiplicity

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

open Spectrum Correlation

variable {d e w g q v G : ℕ} {B A : ℝ}

def ratio (ε r s : ℝ) := (2:ℝ)^((3+ε)*r-3*s)
def multiplier (A B ε r s : ℝ) :=
  4*(W r*(A*(2:ℝ)^(3+ε))^r)*(2*B)^s

theorem geometric_cost (ha : 0 < A) (hb : 0 < B) (ε r s : ℝ) (j : ℕ) :
    4*(W r*(allowance A ε j)^r)*(2*radius B j)^s =
      multiplier A B ε r s * ratio ε r s ^ j := by
  have hx : 0 < (2:ℝ) := by norm_num
  have hel : allowance A ε j = A*(2:ℝ)^(3+ε) * ((2:ℝ)^j)^(3+ε) := by
    rw [allowance,pow_succ',mul_rpow hx.le (by positivity),mul_assoc]
  have hu : 2*radius B j = 2*B / ((2:ℝ)^j)^3 := by rw [radius,mul_div_assoc]
  rw [hel,hu,mul_rpow (by positivity) (by positivity),div_rpow (by positivity) (by positivity),
    ratio,multiplier,← rpow_mul (by positivity),← rpow_natCast_mul (by positivity) 3 s,
    ← rpow_mul_natCast hx.le, mul_comm _ (j:ℝ),rpow_natCast_mul hx.le,
    rpow_sub (by positivity)]
  push_cast
  ring

theorem summable_cost (ha : 0 < A) (hb : 0 < B) (hr : 3/4 < r)
    (he : (3+ε)*r < 3*s) :
    Summable fun j => ((centers A ε j).card:ℝ) * (2*radius B j)^s := by
  have h₀ : 0 < ratio ε r s := by unfold ratio; positivity
  have hl : ratio ε r s < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr he)
  have hh := (summable_geometric_of_lt_one h₀.le hl).mul_left (multiplier A B ε r s)
  refine Summable.of_nonneg_of_le (fun j => by unfold radius; positivity) (fun j => ?_) hh
  rw [← geometric_cost ha hb]
  exact mul_le_mul_of_nonneg_right (labels_bound hr (by unfold allowance; positivity) _)
    (by unfold radius; positivity)

theorem frequent_null (hc : 0 < c) (hb : 0 < B) (hs : 3/4 < s) :
    μH[s] (frequent B c) = 0 := by
  obtain ⟨r,hr,hv⟩ := exists_between hs
  have hp : 0 < r := by linarith
  let ε := (s-r)/r
  have he : 0 < ε := div_pos (sub_pos.mpr hv) hp
  have he' : (3+ε)*r < 3*s := by
    have : ε*r = s-r := div_mul_cancel₀ _ hp.ne'
    linarith
  obtain ⟨A,ha,hh⟩ := shapes hc he
  have h₀ : Tendsto (fun j => 2*radius B j) atTop (𝓝 0) := by
    simpa using (radius_zero B).const_mul 2
  refine Cantor.cover_null (centers A ε) (around B) (by linarith) h₀
    (summable_cost ha hb hr he') (fun j => by unfold radius; positivity) ?_
    (fun _ h => frequent_capture hc hb ha he hh h)
  refine Eventually.of_forall fun j => ⟨by unfold radius; positivity,fun a _ => ?_,le_rfl⟩
  rw [around,Real.ediam_Icc,show center a + radius B j - (center a - radius B j) =
    2*radius B j by ring]

end Multiplicity

end BeyondBox.Pairs
