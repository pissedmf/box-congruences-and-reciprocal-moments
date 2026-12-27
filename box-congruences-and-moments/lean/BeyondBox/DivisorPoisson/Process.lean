module

public import BeyondBox.DivisorPoisson.ProcessAverage
public import BeyondBox.DivisorPoisson.IntegerRates
public import BeyondBox.DivisorPoisson.Tail
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Almost sure dyadic Fourier bands for the marked Poisson process
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open MeasureTheory Real Filter DivisorProfile

theorem ae_eventually_of_summable_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (A : ℕ → Set Ω) {f : ℕ → ℝ} (hf : Summable f)
    (h : ∀ᶠ k : ℕ in atTop, μ.real (A k) ≤ f k) :
    ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, ω ∉ A k := by
  have hs : Summable (fun k => μ.real (A k)) := by
    refine hf.of_norm_bounded_eventually_nat ?_
    filter_upwards [h] with k hk
    rwa [Real.norm_of_nonneg measureReal_nonneg]
  have he := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  apply ae_eventually_notMem
  rw [← he]
  exact ENNReal.ofReal_ne_top

theorem eventual_grid_power {m : ℕ} (hm : 0 < m) :
    ∀ᶠ k : ℕ in atTop, gridBound m k ≤ 2 * ((2:ℝ)^k) ^ (-(1 / (2*(m:ℝ)) : ℝ)) := by
  let a := log 2 / (2*m : ℝ)
  have ha : 0 < a := div_pos (log_pos (by norm_num)) (by positivity)
  filter_upwards [eventually_exp_linear ha 0 (9+16*Real.pi)] with k hk
  rw [zero_mul, zero_add] at hk
  refine (mul_le_mul_of_nonneg_right hk (pow_pos (margin_pos m) k).le).trans ?_
  rw [margin, ← exp_natCast_mul, ← exp_add, rpow_def_of_pos (by positivity), log_pow]
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
  unfold a
  congr 1
  ring

namespace Rates

variable {r : ℕ} {b : ℝ} (p : Rates r b 0)

theorem process_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω → ℕ → ℕ} {Y : Ω → ℕ → ℕ → ℝ} (hl : ProcessLaw μ p.B N Y)
    {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, bandNorm k (poissonFT r b p.B T k (N ω) (Y ω)) ≤
      2 * ((2:ℝ)^k) ^ (-(1 / (2*(p.m:ℝ)) : ℝ)) := by
  have he : Summable (fun k => exp (-(p.depth k:ℝ))) := by
    simpa only [neg_one_mul] using p.summable_depth (u := 1) zero_lt_one
  have hr : Summable (fun k : ℕ => ((2:ℝ)^k)⁻¹) := by
    simpa only [inv_pow] using summable_geometric_of_lt_one (r := (2:ℝ)⁻¹)
      (by norm_num) (by norm_num)
  have hb := ae_eventually_of_summable_real _ ((hr.mul_left 3).add he)
    (p.eventually_process hT hl)
  filter_upwards [hl.nonnegative,hb] with ω hy hω
  filter_upwards [hω, eventual_grid_power p.hm,
    p.depth_atTop.eventually (eventually_exp_linear p.Apos (p.d * (r*T)) 0)]
    with k hk hk' hsize
  refine (p.contract_blocks T (N ω) (Y ω) k).trans
    ((grid_sup p.hm (p.size_retained _ hT _ (fun _ _ => hy _ _)) ?_ ?_).trans hk')
  · have hh := hsize.trans (p.radius_lower k)
    linarith
  · intro i hi
    apply le_of_not_gt
    intro ht
    apply hk
    refine Set.mem_iUnion₂.mpr ⟨p.deficient (p.depth k) (N ω),
      mem_powerset.mpr (filter_subset _ _), rfl, ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨i,hi,ht⟩

end Rates

/-- C09, Lemma (band). On a block of length `B`, the number of points has
law `Poisson(B)`. The sequence of marks consists of uniform positions relative
to the left endpoint. The same `B` and exponent work for every fixed `T > 0`. -/
theorem poisson_band {r : ℕ} {b : ℝ} (hr : 0 < r)
    (hb : 1 < b) (hb' : b < log (↑(r+1:ℕ))) :
    ∃ B : ℕ, 0 < B ∧ ∃ σ : ℝ, 0 < σ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {N : Ω → ℕ → ℕ} {Y : Ω → ℕ → ℕ → ℝ}, ProcessLaw μ B N Y →
      ∀ T : ℝ, 0 < T →
        ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop,
          bandNorm k (poissonFT r b B T k (N ω) (Y ω)) ≤ 2 * ((2:ℝ)^k) ^ (-σ) := by
  obtain ⟨p,B,hB⟩ := integral_rate hr hb hb'
  have hB' : (0:ℝ) < B := p.hB.trans_eq hB
  refine ⟨B, by exact_mod_cast hB', 1 / (2*p.m), by have := p.hm; positivity, ?_⟩
  intro Ω _ μ _ N Y hl T hT
  rw [← hB] at hl ⊢
  exact p.process_bound hl hT

end BeyondBox.DivisorPoisson
