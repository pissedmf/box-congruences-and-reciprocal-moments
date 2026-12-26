module

public import BeyondBox.Spectrum.Bracket

/-!
# Interpolation over all widths and all sample sizes
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

variable {neg : Bool} {S T : ℕ → ℝ}

theorem interpolate (hg : 1 < γ) (h₂ : γ ≤ 2) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hf : Fits γ S T) (h : Checks x γ δ neg T) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ 1/4 → p⁻¹ ≤ S N →
      (1/2-2*δ)/γ^3 ≤ C neg N p x / (N^2*p) ∧
      C neg N p x / (N^2*p) ≤ (1/2+2*δ)*γ^5 := by
  have h₀ := zero_lt_one.trans hg
  have he : ∀ᶠ j in atTop, 1 ≤ δ*(size γ j:ℝ) := by
    filter_upwards [((tendsto_natCast_atTop_atTop.comp (sized hg)).eventually
      (eventually_ge_atTop (1/δ)))] with j hj
    exact (div_le_iff₀ hd).mp hj |>.trans_eq (mul_comm ..)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hf.and (h.and (he.and
    ((tendsto_add_atTop_nat 1).eventually (he.and (size_refined hg))))))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (γ^k))]
    with N hN p hp hl ht
  have hn : γ^k ≤ (N:ℝ) := hN
  have hnp := (pow_pos h₀ k).trans_le hn
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_pow₀ hg.le).trans hn) hg
  have hjk : k ≤ j := le_of_not_gt (fun hlt => hj'.not_ge
    ((pow_le_pow_right₀ hg.le hlt).trans hn))
  obtain ⟨fit,ck,he₁,he₂,hr⟩ := hk _ hjk
  obtain ⟨h₁,h₂',ha,hb⟩ := sized_bounds hg hj hj' hr
  obtain ⟨i,hi,hi',hlo,hup,hu,hv⟩ := bracket hg h₂ hp hl
    ((mul_le_mul_of_nonneg_left ht h₀.le).trans (fit N hj hj'))
  have hx := ((ck _ hi').1.bounds hg he₁).1.trans (C_mono neg x h₁ hlo)
  have hy := (C_mono neg x h₂' hup).trans ((ck _ hi).2.bounds hg he₂).2
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ γ^3))
    trans (1/2-2*δ)*((γ*(size γ j:ℝ))^2*(γ*width γ (i+1)))
    · have hh : 0 ≤ 1/2-2*δ := by linarith
      gcongr
    exact le_of_eq (by ring)
  refine hy.trans ?_
  trans (1/2+2*δ)*((γ^2*N)^2*(γ*p))
  · have hw := width_pos hg i
    gcongr
  exact le_of_eq (by ring)

end Spectrum

end BeyondBox.Pairs
