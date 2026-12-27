module

public import BeyondBox.DivisorPoisson.Integral
public import BeyondBox.DivisorPoisson.Markov

/-!
# Uniform dyadic estimates for the prime-count model
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open MeasureTheory Real Filter DivisorProfile

namespace Rates

variable {r k : ℕ} {b C : ℝ} (p : Rates r b C)

theorem union_patterns {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (k : ℕ) (B : Finset (Fin (p.depth k)) → Set Ω)
    (hc : ∀ s ∈ (p.active (p.depth k)).powerset,
      μ.real (B s) ≤ 3 * (((2:ℝ)^k)^2)⁻¹ + exp (-2*(p.depth k:ℝ))) :
    μ.real (⋃ s ∈ (p.active (p.depth k)).powerset, B s) ≤
      3 * ((2:ℝ)^k)⁻¹ + exp (-(p.depth k:ℝ)) := by
  let R := (2:ℝ)^k
  let J := p.depth k
  have hR : 0 < R := by unfold R; positivity
  refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum hc).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  have hj : (p.active J).card ≤ J := by simpa using card_le_univ (p.active J)
  have hn : (2:ℝ)^(p.active J).card ≤ 2^J := pow_le_pow_right₀ (by norm_num) hj
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
  rw [mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right (p.patterns_le k) (by positivity)).trans ?_
    change R * (3 * (R^2)⁻¹) ≤ 3 * R⁻¹
    field_simp
    exact le_rfl
  · have he : (2:ℝ)^J ≤ exp J := by
      simpa only [← exp_natCast_mul, mul_one] using
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
          (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) J
    refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    change (J:ℝ) + -2 * J ≤ -J
    linarith

theorem eventually_model :
    ∀ᶠ k : ℕ in atTop, ∀ {P : Blocks (p.depth k)} {X : ℝ},
      p.Twisted P X → (∀ j ∈ p.active (p.depth k), p.B-C ≤ harmonic (P j)) →
      (independent P).real (gridBad p.m k (modelFT P r X)) ≤
        3 * ((2:ℝ)^k)⁻¹ + exp (-(p.depth k:ℝ)) := by
  filter_upwards [p.eventually_moment] with k hm
  intro P X ht hw
  let R := (2:ℝ)^k
  let J := p.depth k
  let bad := gridBad p.m k (modelFT P r X)
  have hin : bad ⊆ ⋃ s ∈ (p.active J).powerset, bad ∩ p.pattern P s := by
    intro v hv
    obtain ⟨s,hs,hv'⟩ := p.pattern_cover P v
    exact Set.mem_iUnion₂.mpr ⟨s,hs,hv,hv'⟩
  have hc (s : Finset (Fin J)) (hs : s ∈ (p.active J).powerset) :
      (independent P).real (bad ∩ p.pattern P s) ≤ 3 * (R^2)⁻¹ + exp (-2*(J:ℝ)) := by
    rcases le_total J (s.card * (p.m+24)) with h|h
    · exact (measureReal_mono Set.inter_subset_right).trans
        ((p.pattern_rare P hw s (mem_powerset.mp hs) h).trans
          (le_add_of_nonneg_left (by positivity)))
    · rw [← measureReal_restrict_apply ((Set.to_countable bad).measurableSet)]
      exact (grid_error p.hm (fun v => (model_shift P r X v).choose_spec.bounded)
        (measurable_countable_shift (model_shift P r X)) (hm ht s h)).trans (le_add_of_nonneg_right (exp_pos _).le)
  exact (measureReal_mono (μ := independent P) hin (measure_ne_top _ _)).trans
    (p.union_patterns k (fun s => bad ∩ p.pattern P s) hc)

end Rates

end BeyondBox.DivisorPoisson
