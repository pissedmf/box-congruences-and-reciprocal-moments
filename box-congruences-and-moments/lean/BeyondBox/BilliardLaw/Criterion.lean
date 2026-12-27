module

public import BeyondBox.BilliardLaw.Convergence
public import BeyondBox.BilliardLaw.Divergence

/-!
# The rectangular billiard criterion
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory
open BeyondBox.DoublePell

theorem Gauge.mult {ψ : ℕ → ℝ} (hψ : Gauge ψ) (k : ℕ) :
    Gauge (fun n => ((k : ℝ) + 1) * ψ n) := by
  constructor
  · intro n hn
    exact mul_pos (by positivity) (hψ.pos _ hn)
  · intro m n hm h
    exact mul_le_mul_of_nonneg_left (hψ.anti hm h) (by positivity)

theorem convergence (hF : FordUpper) {ψ : ℕ → ℝ} (hψ : Gauge ψ)
    (hs : Summable (dyadicTerm ψ)) :
    ∀ᵐ α : ℝ, 0 < α → Tendsto (scaledGap ψ α) atTop atTop ∧ ¬ smallGapIO ψ α := by
  have hh (k : ℕ) : Summable (dyadicTerm (fun n => ((k : ℝ) + 1) * ψ n)) := by
    unfold dyadicTerm at hs ⊢
    simpa only [mul_assoc] using hs.mul_left ((k : ℝ) + 1)
  have h (k : ℕ) := convergence_io hF (hψ.mult k) (hh k)
  filter_upwards [ae_all_iff.mpr h, convergence_io hF hψ hs] with α hα hn
  intro hp
  refine ⟨tendsto_atTop.2 ?_, fun hio => ?_⟩
  · intro b
    obtain ⟨k,hk⟩ := exists_nat_gt b
    filter_upwards [hα k hp,eventually_ge_atTop 1] with N hN hN'
    refine le_trans (show b ≤ (k : ℝ) + 1 by linarith) (le_of_not_gt ?_)
    exact fun hv => hN.not_ge ((scaledGap_le hψ hN').mp hv.le)
  · unfold smallGapIO at hio
    obtain ⟨N,hN,hN'⟩ := (hio.and_eventually (hn hp)).exists
    exact hN.not_gt hN'

/-- Exact normalization of the dyadic series (all terms from i=3 onward). -/
def seriesTerm (ψ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ψ (2 ^ i) / ((i : ℝ) ^ (2*c) * (log i) ^ 3)

theorem dyadicTerm_eq {ψ : ℕ → ℝ} {i : ℕ} (hi : 2 ≤ i) :
    dyadicTerm ψ i = seriesTerm ψ i := by
  have hi' : 1 < (i : ℝ) := by exact_mod_cast (show 1 < i by omega)
  have hi₀ : 0 < (i : ℝ) := by linarith
  have hl := log_pos hi'
  rw [dyadicTerm, density, mul_pow, ← rpow_mul_natCast hi₀.le,
    ← rpow_mul_natCast hl.le, seriesTerm]
  rw [show -c * ((2:ℕ) : ℝ) = -(2*c) by push_cast; ring,
    show -(3/2 : ℝ) * ((2:ℕ) : ℝ) = -((3:ℕ) : ℝ) by norm_num,
    rpow_neg hi₀.le, rpow_neg hl.le, rpow_natCast, div_eq_mul_inv, mul_inv]

theorem summable_criterion (ψ : ℕ → ℝ) :
    Summable (dyadicTerm ψ) ↔ Summable (fun i => seriesTerm ψ (i+3)) := by
  rw [← summable_nat_add_iff 3 (f := dyadicTerm ψ)]
  have he : (fun i : ℕ => dyadicTerm ψ (i+3)) = (fun i => seriesTerm ψ (i+3)) := by
    exact funext fun _ => dyadicTerm_eq (by omega)
  rw [he]

/-- B10, Theorem 1, with the quotient limits in each case. -/
theorem criterion (hF : FordUpper) (hT : Tables) {ψ : ℕ → ℝ} (hψ : Gauge ψ) :
    ∀ᵐ α : ℝ, 0 < α →
      (smallGapIO ψ α ↔ ¬ Summable (fun i => seriesTerm ψ (i+3))) ∧
      (¬ Summable (fun i => seriesTerm ψ (i+3)) → liminf (scaledGap ψ α) atTop = 0) ∧
      (Summable (fun i => seriesTerm ψ (i+3)) → Tendsto (scaledGap ψ α) atTop atTop) := by
  simp only [← summable_criterion ψ]
  by_cases h : Summable (dyadicTerm ψ)
  · filter_upwards [convergence hF hψ h] with α hα ha
    exact ⟨iff_of_false (hα ha).2 (not_not.mpr h),fun h' => (h' h).elim,fun _ => (hα ha).1⟩
  · filter_upwards [divergence hF hT hψ h] with α hα ha
    exact ⟨iff_of_true (hα ha).2 h,fun _ => (hα ha).1,fun h' => (h h').elim⟩

end BeyondBox.BilliardLaw
