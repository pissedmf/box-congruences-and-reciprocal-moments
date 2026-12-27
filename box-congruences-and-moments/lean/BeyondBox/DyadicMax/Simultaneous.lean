module

public import BeyondBox.DyadicMax.Rate

/-!
# Simultaneous rates and the B08 exponent range
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Pairs.Variance Filter MeasureTheory

/-- The strict B08 rate condition after clearing the positive denominators. -/
def admissible (μ t β : ℝ) : Prop := (3*μ-2)*β + (2*μ-2)*t < 4

variable {μ t β c K : ℝ}

theorem admissible_iff (hμ : 2 ≤ μ) :
    admissible μ t β ↔ β < (2*(2+t)/μ - 2*t) / (3 - 2/μ) := by
  have hp : 0 < μ := by linarith
  have hq : 2/μ ≤ 1 := (div_le_one hp).mpr hμ
  rw [admissible, lt_div_iff₀ (by linarith : 0 < 3-2/μ)]
  field_simp
  constructor <;> intro h <;> linarith

/-- Increase the irrationality parameter a little while retaining both strictly negative
powers of the joint failure bound. -/
theorem choose_exponent (hμ : 2 ≤ μ) (ht : 0 < t) (hβ : 0 < β)
    (ha : admissible μ t β) :
    ∃ κ : ℝ, μ < κ ∧ 2/κ ≤ 1 ∧ 2*β-2+t < 0 ∧
      β*(3-2/κ) - 4/κ + t*(2-2/κ) < 0 := by
  unfold admissible at ha
  have hden : 0 < 3*β+2*t := by positivity
  have hlt : μ < (4+2*β+2*t) / (3*β+2*t) := (lt_div_iff₀ hden).mpr (by linarith)
  obtain ⟨κ,hk,hk'⟩ := exists_between hlt
  have hp : 0 < κ := by linarith
  have hq : 2/κ ≤ 1 := (div_le_one hp).mpr (by linarith)
  have h₂ : β*(3-2/κ) - 4/κ + t*(2-2/κ) < 0 := by
    have := (lt_div_iff₀ hden).mp hk'
    field_simp
    linarith
  have h₁ : 2*β-2+t < 0 := by
    rw [show 4/κ = 2*(2/κ) by ring] at h₂
    have he := mul_nonneg (by positivity : 0 ≤ β+2+t) (sub_nonneg.mpr hq)
    linarith
  exact ⟨κ,hk,hq,h₁,h₂⟩

/-- Rational pairs slightly larger in both coordinates stay in the strict range. -/
theorem rational_above (hμ : 2 ≤ μ) (ha : admissible μ t β) :
    ∃ a b : ℚ, t < (a:ℝ) ∧ β < (b:ℝ) ∧ admissible μ a b := by
  unfold admissible at *
  have hp : 0 < 2*μ-2 := by linarith
  have hq : 0 < 3*μ-2 := by linarith
  obtain ⟨a,ha₁,ha₂⟩ := exists_rat_btwn
    ((lt_div_iff₀ hp).mpr (show t * (2*μ-2) < 4 - (3*μ-2)*β by linarith))
  replace ha₂ := (lt_div_iff₀ hp).mp ha₂
  obtain ⟨b,hb₁,hb₂⟩ := exists_rat_btwn
    ((lt_div_iff₀ hq).mpr (show β * (3*μ-2) < 4 - (2*μ-2)*(a:ℝ) by linarith))
  replace hb₂ := (lt_div_iff₀ hq).mp hb₂
  exact ⟨a,b,ha₁,hb₁,by linarith⟩

namespace Counter

variable {ι : Type*} {C : Counter ι} {s : Finset ι}

theorem Rate.relax {t' β' c' y : ℝ} (h : C.Rate s K t' β' c' y)
    (hK : 0 < K) (ht : t ≤ t') (hβ : β ≤ β') (hc' : 0 < c') (hc : c' ≤ c) :
    C.Rate s K t β c y := by
  unfold Rate at *
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn'
  intro z hz p hp hp'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hlo : c' * (n:ℝ)^(-t') ≤ p :=
    (mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg ht))
      (by positivity) (hc'.le.trans hc)).trans hp
  exact (hn z hz p hlo hp').trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hβ)) (by positivity))

/-- One exceptional null set for all exponents in the open B08 range, all positive
lower-window constants and every direction in the prescribed finite family. -/
theorem ae_all_rates (hμ : 2 ≤ μ)
    (hB : ∀ κ : ℝ, μ < κ → C.BlockEstimates s (4/κ) (2/κ))
    (hK : 0 < K) (hM : ∀ᶠ (n : ℕ) in atTop, (n:ℝ)^2 ≤ K * C.mass n) :
    ∀ᵐ y ∂law, ∀ t β c : ℝ, 0 < t → 0 < β →
      β < (2*(2+t)/μ - 2*t) / (3 - 2/μ) → 0 < c → C.Rate s K t β c y := by
  have hrat : ∀ᵐ y ∂law, ∀ (a b : ℚ) (k : ℕ), 0 < (a:ℝ) → 0 < (b:ℝ) →
      admissible μ a b → C.Rate s K a b (1 / ((k:ℝ)+1)) y := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun k => ?_
    by_cases h : 0 < (a:ℝ) ∧ 0 < (b:ℝ) ∧ admissible μ a b
    · obtain ⟨κ,hκ,hq,h₁,h₂⟩ := choose_exponent hμ h.1 h.2.1 h.2.2
      have hc : 0 < 1 / ((k:ℝ)+1) := by positivity
      exact (C.ae_rate hc h.1.le h.2.1.le hq h₁ h₂ (hB κ hκ) hK hM).mono
        fun _ hy _ _ _ => hy
    · exact Eventually.of_forall fun _ ha hb hh => (h ⟨ha,hb,hh⟩).elim
  filter_upwards [hrat] with y hy
  intro t β c ht hβ ha hc
  obtain ⟨a,b,ha',hb',hab⟩ := rational_above hμ ((admissible_iff hμ).mpr ha)
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / c)
  have hk' : 1 / ((k:ℝ)+1) ≤ c := by
    rw [div_le_iff₀ (by positivity)]
    have h := (div_lt_iff₀ hc).mp hk
    linarith
  exact (hy a b k (ht.trans ha') (hβ.trans hb') hab).relax hK ha'.le hb'.le (by positivity) hk'

end Counter

end BeyondBox.DyadicMax
