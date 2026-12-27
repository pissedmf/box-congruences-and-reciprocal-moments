module

public import BeyondBox.SparseSieve.Constants
public import BeyondBox.Pairs.PrimeBins

/-!
# Partial summation for the marked primes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real MeasureTheory BeyondBox.Pairs.PrimeBins BeyondBox.Pairs

def band (L : ℝ) := segment (ρ * L) (β * L)

theorem mem_band {p : ℕ} {L : ℝ} :
    p ∈ band L ↔ p.Prime ∧ ρ * L ≤ log p ∧ log p < β * L := mem_segment

def mark (t : ℝ) := 1 - t / β

def kernel (t : ℝ) := mark t / (1 - t)

private def slope (t : ℝ) := (1/β - 1) / (1-t)^2

theorem ordered : ρ ≤ β := by norm_num [ρ, β]

theorem between {t : ℝ} (ht : t ∈ Set.Icc ρ β) : 0 < t ∧ t < 1 :=
  ⟨lt_of_lt_of_le (by norm_num [ρ]) ht.1, lt_of_le_of_lt ht.2 (by norm_num [β])⟩

private theorem derivKernel {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun x => -kernel x) (slope t) t := by
  have h := (((hasDerivAt_id' t).div_const β).const_sub 1).div
    ((hasDerivAt_id' t).const_sub 1) (sub_ne_zero.mpr ht.ne')
  convert h.neg using 1
  · rfl
  unfold slope
  have hb : 0 < β := by norm_num [β]
  have : 0 < 1-t := sub_pos.mpr ht
  field_simp
  ring

private theorem slope_cont : ContinuousOn slope (Set.Icc ρ β) := by
  unfold slope
  fun_prop (disch := intro t ht; exact pow_ne_zero _ (sub_ne_zero.mpr (between ht).2.ne'))

private theorem slope_integral {t : ℝ} (ht : t ∈ Set.Icc ρ β) :
    (∫ u in t..β, slope u) = kernel t := by
  have hsub : Set.uIcc t β ⊆ Set.Icc ρ β := by
    rw [Set.uIcc_of_le ht.2]
    exact Set.Icc_subset_Icc ht.1 le_rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => derivKernel (between (hsub hx)).2) (slope_cont.mono hsub).intervalIntegrable]
  have he : kernel β = 0 := by norm_num [kernel, mark, β]
  rw [he]
  ring

private theorem partial_summation {L : ℝ} (hL : 0 < L) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume ρ β ∧
      (∀ t ∈ Set.Icc ρ β, g t = mass (segment (ρ * L) (t * L)) * slope t) ∧
      (∑ p ∈ band L, (p:ℝ)⁻¹ * kernel (log p / L)) = ∫ t in ρ..β, g t := by
  let f (p : ℕ) := (Set.Ioc (log p / L) β).indicator (fun t => (p:ℝ)⁻¹ * slope t)
  have ht (p) (hp : p ∈ band L) : log p / L ∈ Set.Icc ρ β := by
    obtain ⟨_, h₁, h₂⟩ := mem_band.mp hp
    exact ⟨(le_div_iff₀ hL).mpr h₁, (div_le_iff₀ hL).mpr h₂.le⟩
  have hi (p : ℕ) (_ : p ∈ band L) : IntervalIntegrable (f p) volume ρ β := by
    rw [intervalIntegrable_iff]
    have hh : ContinuousOn slope (Set.uIcc ρ β) := by
      rw [Set.uIcc_of_le ordered]
      exact slope_cont
    exact (intervalIntegrable_iff.mp
      ((continuousOn_const.mul hh).intervalIntegrable)).indicator measurableSet_Ioc
  refine ⟨fun t => ∑ p ∈ band L, f p t, ?_, ?_, ?_⟩
  · convert IntervalIntegrable.sum (band L) hi using 1
    ext t; exact (Finset.sum_apply t (band L) f).symm
  · intro t ht'
    have he : segment (ρ * L) (t * L) =
        (band L).filter (fun p : ℕ => t ∈ Set.Ioc (log p / L) β) := by
      ext p
      simp only [mem_filter, mem_segment, Set.mem_Ico, mem_band, Set.mem_Ioc,
        div_lt_iff₀ hL]
      have hle := mul_le_mul_of_nonneg_right ht'.2 hL.le
      exact ⟨fun ⟨hp,h₁,h₂⟩ => ⟨⟨hp,h₁,h₂.trans_le hle⟩,h₂,ht'.2⟩,
        fun ⟨⟨hp,h₁,_⟩,h₂,_⟩ => ⟨hp,h₁,h₂⟩⟩
    rw [he,mass,sum_mul,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : t ∈ Set.Ioc (log p / L) β <;> simp [f,h]
  · rw [intervalIntegral.integral_finsetSum hi]
    refine sum_congr rfl fun p hp => ?_
    have hx := ht p hp
    unfold f
    rw [intervalIntegral.integral_of_le ordered, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr
        (Set.Ioc_subset_Ioc hx.1 le_rfl), ← intervalIntegral.integral_of_le hx.2,
      intervalIntegral.integral_const_mul, slope_integral hx]

private def majorant (t : ℝ) := (log t - log ρ + 1/10000) * slope t

private def antideriv (t : ℝ) :=
  (log t - log ρ + 1/10000) * (1/β-1) / (1-t) -
  (1/β-1) * (log t - log (1-t))

private theorem deriv_majorant {t : ℝ} (ht : t ∈ Set.Icc ρ β) :
    HasDerivAt antideriv (majorant t) t := by
  obtain ⟨h₁,h₂⟩ := between ht
  have h₃ := sub_pos.mpr h₂
  have h := hasDerivAt_log h₁.ne'
  have hk := (hasDerivAt_id' t).const_sub 1
  have hd := (((((h.sub_const (log ρ)).add_const (1/10000)).mul_const (1/β-1)).div
    hk h₃.ne').sub ((h.sub (hk.log h₃.ne')).const_mul (1/β-1)))
  convert hd using 1
  · rfl
  unfold majorant slope
  have hb : 0 < β := by norm_num [β]
  field_simp
  ring

private theorem majorant_integral :
    IntervalIntegrable majorant volume ρ β ∧
      (∫ t in ρ..β, majorant t) ≤ 2202/10000 + 1/10000 := by
  have hi : IntervalIntegrable majorant volume ρ β := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ordered]
    unfold majorant
    refine ContinuousOn.mul ?_ slope_cont
    fun_prop (disch := intro t ht; exact (between ht).1.ne')
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => deriv_majorant (by rwa [Set.uIcc_of_le ordered] at ht)) hi]
  have h := integral_bound
  rw [log_div (by norm_num [β]) (by norm_num [ρ]),
    log_div (by norm_num [β]) (by norm_num [ρ])] at h
  norm_num [antideriv, β, ρ] at h ⊢
  linarith

/-- Mertens' theorem controls the full weighted sum uniformly in the level. -/
theorem band_integral (h : Mertens) {L : ℝ} (hL : 1000 ≤ L) :
    (∑ p ∈ band L, (p:ℝ)⁻¹ * kernel (log p / L)) ≤ 2202/10000 + 1/10000 := by
  have hpos : 0 < L := by linarith
  have hρ : 0 < ρ := by norm_num [ρ]
  have hlow : 425 ≤ ρ * L := by unfold ρ; linarith
  obtain ⟨g,hi,hg,he⟩ := partial_summation hpos
  rw [he]
  refine le_trans (intervalIntegral.integral_mono_on ordered hi majorant_integral.1 ?_)
    majorant_integral.2
  intro t ht
  rw [hg t ht, majorant]
  have hs : 0 ≤ slope t := div_nonneg (by norm_num [β]) (sq_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ hs
  have ht' := (between ht).1
  have hsub := mul_le_mul_of_nonneg_right ht.1 hpos.le
  have hm := (accuracy h (by linarith : 20 ≤ ρ * L) hsub).estimate
    (ρ * L) ⟨le_rfl, hsub⟩
  have he' : (segment (ρ * L) (t * L)).filter (fun p : ℕ => ρ * L ≤ log p) =
      segment (ρ * L) (t * L) := filter_true_of_mem (fun _ hp => (mem_segment.mp hp).2.1)
  rw [PrimeSum.tail, he', log_mul ht'.ne' hpos.ne', log_mul hρ.ne' hpos.ne'] at hm
  have hd : 2 / (ρ * L)^2 ≤ (1:ℝ)/10000 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith [(abs_le.mp hm).2]

end BeyondBox.SparseSieve
