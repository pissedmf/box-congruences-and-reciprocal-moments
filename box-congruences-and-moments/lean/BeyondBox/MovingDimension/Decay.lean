module

public import BeyondBox.MovingDimension.Neighborhood
public import BeyondBox.MovingDimension.Powers

/-!
# Uniform probability estimates from the single-scale second moment
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Real BeyondBox.Pairs.Spectrum BeyondBox.SelbergArc
open scoped Classical

namespace BeyondBox.MovingDimension

open scoped Topology ENNReal

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ}
variable {N M i j m : ℕ} {μ t θ ε D d K c C A γ δ p q u v x y a b r : ℝ}

open BeyondBox.Pairs.Variance

/-- The variance bound implies the full relative gain with any strict slack. -/
theorem Variance.deviation_rate (hv : Variance s ξ μ) (hμ : 2 ≤ μ) (ht : 0 < t)
    (hd : 0 < d) (hd' : d < gain μ t) (hK : 0 < K) (ha : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ u p : ℝ,
    0 < p → p ≤ 3/4 → p⁻¹ ≤ K*(N:ℝ)^t →
    law.real (deviation s ξ N u p A) ≤ B*(N:ℝ)^(-d) := by
  obtain ⟨θ,ε,hθ,hθ',hθ'',he,he₁,he₂⟩ := exponents hμ ht hd hd'
  obtain ⟨C,hc,h⟩ := hv θ hθ hθ' ε he
  have ht' : t < 2 := by linarith [gain_le hμ ht]
  refine ⟨C/A^2*(K+K^(2-2*θ)),by positivity,?_⟩
  filter_upwards [scale_fits ht' K,h,eventually_ge_atTop 1] with N hn hh hN u p hp hp' hw
  have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have h₀ := zero_lt_one.trans_le h₁
  have hl : 1/(N:ℝ)^2 ≤ p := by
    rw [one_div,inv_le_comm₀ (by positivity) hp]
    exact hw.trans hn
  refine (chebyshev (count_good (s N) ξ u p) (by positivity : 0 < A*N^2*p)
    (m:=(s N).card*p) (fun _ hx => hx)).trans ?_
  exact (div_le_div_of_nonneg_right (hh u p hl hp') (by positivity)).trans
    (relative_bound h₁ hp hK hc ha hw hθ'' he₁ he₂)

theorem Variance.neighborhood_rate (hv : Variance s ξ μ) (hμ : 2 ≤ μ) (ht : 0 < t)
    (hd : 0 < d) (hd' : d < gain μ t) (hK : 0 < K) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ u p : ℝ,
    0 < p → p ≤ 1/2 → p⁻¹ ≤ K*(N:ℝ)^t →
    law.real (neighborhood s ξ N u p δ c) ≤ B*(N:ℝ)^(-d) := by
  obtain ⟨B,hB,h⟩ := hv.deviation_rate hμ ht hd hd'
    (by positivity : 0 < 2*K) (by positivity : 0 < δ*c/4)
  refine ⟨B+B,by positivity,?_⟩
  filter_upwards [h] with N hn u p hp hp' hw
  have he (v q : ℝ) (hl : p/2 ≤ q) (hu : q ≤ 3/4) :
      law.real (deviation s ξ N v q (δ*c/4)) ≤ B*(N:ℝ)^(-d) := by
    refine hn v q ((half_pos hp).trans_le hl) hu ?_
    have ha := (inv_le_inv₀ ((half_pos hp).trans_le hl) (half_pos hp)).mpr hl
    rw [inv_div,div_eq_mul_inv] at ha
    rw [mul_assoc]
    exact ha.trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  have hb := mul_le_mul_of_nonneg_right hδ' hp.le
  have ha := mul_pos hδ hp
  rw [neighborhood,add_mul]
  exact (measureReal_union_le ..).trans
    (add_le_add (he _ _ (by linarith) (by linarith)) (he _ _ (by linarith) (by linarith)))

end BeyondBox.MovingDimension
