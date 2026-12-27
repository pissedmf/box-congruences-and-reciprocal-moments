module

public import BeyondBox.HyperTranslate.SignedRates

/-!
# The signed block hypotheses imply the row criteria at the optimized denominator
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.HyperTranslate

open HyperCompletion
open scoped Topology

variable {q U H K : ℕ → ℕ} {a : ℕ → ℤ} {η ρ ε : ℝ}

theorem signed_to_bound (bh : BH) (hq : Tendsto q atTop atTop)
    (hu : logScale q U (20/31)) (hh : logScale q H (20/31)) (hk : logScale q K (9/31))
    (ha : ∀ᶠ n in atTop, IsCoprime (a n) (q n : ℤ))
    (hη : 0 < η) (hη' : η < 1/31) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : ℕ,
      SignedBound (a n) (q n) x (U n) (H n) (K n) η ((q n:ℝ)^(7/31-ρ+ρ/2)) →
      row (a n) (q n) (U n) (H n) (K n) x ≤
        ε * ((H n:ℝ) * mass (q n) (U n) (H n)^2) := by
  obtain ⟨L,hl,h⟩ := bh
  have hku := (rate_nat hq hk (by norm_num)).smaller (rate_nat hq hu (by norm_num)) (by norm_num)
  filter_upwards [ha, gap_affordable hq hk hη', rowCap_saving hl hq hu hh hk hη hη' hρ hε,
    (hk.grow hq (by norm_num)).eventually (eventually_gt_atTop 0), hk.lt hq (by norm_num),
    hku, hu.lt hq (by norm_num), (hh.grow hq (by norm_num)).eventually (eventually_gt_atTop 0)]
    with n han hd hs hkn hkq hku' huq hhn
  intro x hx
  have hqn := hkn.trans hkq
  have hm := (row_signed hl h hx (by positivity) hd han hkn hkq
    (Nat.cast_le.mp hku'.le) huq.le hhn).trans hs
  rw [div_le_iff₀ (by positivity : 0 < (q n:ℝ))] at hm
  exact hm.trans_eq (by field_simp)

/-- The excluded pairs and extreme blocks are covered by the box estimate.
Any fixed power saving on the remaining signed block suffices. -/
theorem row_of_signed (bh : BH) (h : SignedCriterion) :
    RowCriterion (20/31) (9/31) := by
  obtain ⟨η,ρ,hη,hη',hρ,h⟩ := h
  intro q H K a hq hh hk ha ε hε
  filter_upwards [signed_to_bound bh hq hh hh hk ha hη hη' hρ hε,
    h q H K a hq hh hk ha (ρ/2) (half_pos hρ)] with n hs hx
  exact fun x => hs x (hx x)

end BeyondBox.HyperTranslate
