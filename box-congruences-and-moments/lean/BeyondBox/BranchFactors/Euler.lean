module

public import BeyondBox.BranchFactors.Geo
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Positive Euler products from a uniform local loss estimate
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BranchFactors

variable {I : Nat.Primes → ℝ} {b C : ℝ}

/-- A finite set of exceptional primes disappears in the cofinite filter. -/
theorem euler (hp : ∀ p, 0 < I p) (hb : b < 1)
    (he : ∀ᶠ p : Nat.Primes in cofinite, |I p - 1| ≤ C * (p.val : ℝ) ^ (b-2)) :
    Summable (fun p => |I p - 1|) ∧ Multipliable I ∧ 0 < ∏' p, I p := by
  have hs := (Real.summable_nat_rpow.mpr (show b-2 < -1 by linarith)).subtype Nat.Prime
  have hsum : Summable (fun p => I p - 1) :=
    (hs.mul_left C).of_norm_bounded_eventually (by
      filter_upwards [he] with p h
      rw [Real.norm_eq_abs]
      exact h)
  have hlog : Summable (fun p => log (I p)) :=
    (Real.summable_log_one_add_of_summable hsum).congr (fun p => by
      rw [show 1 + (I p - 1) = I p by ring])
  refine ⟨hsum.abs,Real.multipliable_of_summable_log hp hlog,?_⟩
  rw [← Real.rexp_tsum_eq_tprod hp hlog]
  exact exp_pos _

theorem euler_excess (hp : ∀ p, 0 < I p) (hb : b < 1) (hb' : 0 ≤ b)
    (he : ∀ᶠ p : Nat.Primes in cofinite, 0 ≤ I p - (1 - (p.val:ℝ)^(-2:ℝ)) ∧
      I p - (1 - (p.val:ℝ)^(-2:ℝ)) ≤ C * (p.val:ℝ) ^ (b-2)) (hc : 0 ≤ C) :
    Summable (fun p => |I p - 1|) ∧ Multipliable I ∧ 0 < ∏' p, I p := by
  apply euler (C := C+1) hp hb
  filter_upwards [he] with p h
  have hm : (1:ℝ) ≤ p.val := by exact_mod_cast p.prop.pos
  have hlo := rpow_le_rpow_of_exponent_le hm (by linarith : (-2:ℝ) ≤ b-2)
  have hhi : 0 ≤ C * (p.val:ℝ) ^ (b-2) := by positivity
  have hk : 0 ≤ (p.val:ℝ) ^ (-2:ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

variable {p ω : ℝ} {ι : Type*} [Fintype ι] {m : ℕ}

/-- The formula after grouping by a simple projective root and the exact valuation. -/
def goodIntegral (p ω : ℝ) (c : ι → Pattern m) (roots : ι → ℕ) :=
  1 - p^(-2:ℝ) + (1-p⁻¹)^2 * ∑ i, (roots i:ℝ) *
    ∑' n : ℕ, branchSeries p ω (c i).index (c i).powerIndex n

theorem good_estimate (hp : 2 ≤ p) (hw : 0 ≤ ω) (hθ : ω*m < 1)
    (c : ι → Pattern m) {roots : ι → ℕ} {r : ℕ} (hr : ∑ i, roots i ≤ r) :
    0 ≤ goodIntegral p ω c roots - (1 - p^(-2:ℝ)) ∧
    goodIntegral p ω c roots - (1 - p^(-2:ℝ)) ≤ r * geomCost (ω*m) * p^(ω*m-2) := by
  have hp' : 0 < p := by linarith
  have hcoef : (1-p⁻¹)^2 ≤ 1 := by
    have h₁ := inv_le_one_of_one_le₀ (by linarith : 1 ≤ p)
    nlinarith [inv_pos.mpr hp']
  have hg := geomCost_pos hθ
  let X := fun i => ∑' n : ℕ, branchSeries p ω (c i).index (c i).powerIndex n
  have hx : ∀ i, 0 ≤ X i := fun i => tsum_nonneg ((c i).series_nonneg hp hw)
  have hy : 0 ≤ ∑ i, (roots i:ℝ) * X i :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (hx i)
  rw [goodIntegral,add_sub_cancel_left]
  refine ⟨mul_nonneg (sq_nonneg _) hy,(mul_le_of_le_one_left hy hcoef).trans ?_⟩
  calc
    _ ≤ ∑ i, (roots i:ℝ) * (p^(ω*m-2)*geomCost (ω*m)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((c i).series hp hw hθ).2 (by positivity)
    _ = ((∑ i, roots i):ℕ) * (p^(ω*m-2)*geomCost (ω*m)) := by rw [Nat.cast_sum,sum_mul]
    _ ≤ (r:ℝ) * (p^(ω*m-2)*geomCost (ω*m)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
    _ = _ := by ring

theorem good_pos (hp : 2 ≤ p) (hw : 0 ≤ ω) (hθ : ω*m < 1)
    (c : ι → Pattern m) (roots : ι → ℕ) : 0 < goodIntegral p ω c roots := by
  have h := (good_estimate hp hw hθ c (roots := roots) le_rfl).1
  linarith [rpow_lt_one_of_one_lt_of_neg (by linarith : 1 < p) (by norm_num : (-2:ℝ) < 0)]

theorem positive_product (hw : 0 ≤ ω) (hθ : ω*m < 1)
    (c : ι → Pattern m) (roots : Nat.Primes → ι → ℕ) (r : ℕ)
    (hp : ∀ p, 0 < I p)
    (he : ∀ᶠ p : Nat.Primes in cofinite,
      I p = goodIntegral (p.val:ℝ) ω c (roots p) ∧ ∑ i, roots p i ≤ r) :
    Summable (fun p => |I p - 1|) ∧ Multipliable I ∧ 0 < ∏' p, I p := by
  apply euler_excess (C := r * geomCost (ω*m)) hp hθ (by positivity)
  · filter_upwards [he] with p h
    rw [h.1]
    exact good_estimate (by exact_mod_cast p.prop.two_le) hw hθ c h.2
  · exact mul_nonneg (Nat.cast_nonneg _) (geomCost_pos hθ).le

end BeyondBox.BranchFactors
