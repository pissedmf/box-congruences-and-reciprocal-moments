module

public import BeyondBox.LocalTitchmarsh.Bands
public import Mathlib.Data.Nat.Choose.Sum

/-!
# The saving exponent after all marked lists have been counted
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open Real Filter

variable {ι : Type*} [Fintype ι]

/-- Probability of failure on all four primary lists, for the actual dyadic band counts. -/
def primaryRate (K : ℕ) (α : ι → ℝ) (ρ η L : ℝ) : ℝ :=
  failureRate K (fun i => bandSizes L ρ η (α i))

/-- Power of L before absorbing the binomial factors. -/
def rateExponent (α : ι → ℝ) (ρ η : ℝ) : ℝ :=
  -((∑ i, α i) - Fintype.card ι * ρ - 3 * Fintype.card ι * η)

/-- Both constants are independent of L. The lower bound is also needed because
the error in the leading norm is relative to the probability of failure. -/
theorem primary_rate_order {K : ℕ} (hK : 0 < K) (α : ι → ℝ) {ρ η : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 < η) (hη' : η ≤ 1)
    (hl : ∀ i, ρ + 8 * η ≤ α i) (hu : ∀ i, α i ≤ 1/2) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ L : ℝ in atTop,
      a * (L ^ rateExponent α ρ η * (log L) ^ ((K - 1) * (4 * Fintype.card ι))) ≤
        primaryRate K α ρ η L ∧
      primaryRate K α ρ η L ≤
        b * (L ^ rateExponent α ρ η * (log L) ^ ((K - 1) * (4 * Fintype.card ι))) := by
  let c := η / (4 * log 2)
  let C := (log 2)⁻¹
  let D := Fintype.card ι * (5 * log 2)
  have ht := log_two_pos
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := inv_pos.mpr ht
  refine ⟨exp (-D) * (c ^ (K - 1) / ((K - 1).factorial : ℝ)) ^ (4 * Fintype.card ι),
    exp D * (K * C ^ (K - 1)) ^ (4 * Fintype.card ι), by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop ((4 * K + 5) * log 2 / η)] with L hL hlong
  have hy := log_nonneg hL
  rw [div_le_iff₀ hη] at hlong
  have hsize : 5 * log 2 ≤ η * log L := by
    linarith only [hlong, show (0 : ℝ) ≤ K * log 2 by positivity]
  have hy' : 5 * log 2 ≤ log L := hsize.trans (mul_le_of_le_one_left hy hη')
  have hmin : 1 ≤ C * log L := by
    rw [show C * log L = log L / log 2 by unfold C; rw [div_eq_mul_inv, mul_comm],
      le_div_iff₀ ht]
    linarith
  have hboth (i : ι) (r : Fin 4) :
      c * log L + K ≤ bandSizes L ρ η (α i) r ∧
      (bandSizes L ρ η (α i) r : ℝ) ≤ C * log L := by
    have hb := abs_le.mp (band_error hL hρ (hl i) hsize r)
    have h₁ := mul_le_mul_of_nonneg_right (hl i) hy
    have h₂ := mul_le_mul_of_nonneg_right (hu i) hy
    have h₃ := mul_nonneg hρ hy
    constructor
    · apply (mul_le_mul_iff_left₀ (show 0 < 4 * log 2 by positivity)).mp
      rw [add_mul, mul_right_comm c, show c * (4 * log 2) = η by
        unfold c; exact div_mul_cancel₀ _ (by positivity)]
      linarith
    · apply (mul_le_mul_iff_left₀ ht).mp
      rw [mul_right_comm C, show C * log 2 = 1 from inv_mul_cancel₀ ht.ne']
      linarith
  have hf := failureRate_bounds hK hL hc.le hmin (fun i r => (hboth i r).1)
    (fun i r => (hboth i r).2) (total_band_error hL hρ α hl hsize)
  unfold primaryRate rateExponent
  dsimp only [D]
  constructor
  · refine le_trans ?_ hf.1
    exact le_of_eq (by ring)
  · exact hf.2.trans_eq (by ring)

/-- The power of log L is harmless for any strictly positive margin in the L exponent. -/
theorem absorb_log_power {t u : ℝ} (d : ℕ) (h : t < u) :
    ∀ᶠ L : ℝ in atTop, L ^ t * (log L) ^ d ≤ L ^ u := by
  have hh := (isLittleO_log_rpow_rpow_atTop (d : ℝ) (sub_pos.mpr h)).bound zero_lt_one
  filter_upwards [hh, eventually_ge_atTop (1 : ℝ)] with L hL hl
  have hx := zero_lt_one.trans_le hl
  rw [rpow_natCast, Real.norm_of_nonneg (pow_nonneg (log_nonneg hl) _),
    Real.norm_of_nonneg (rpow_nonneg hx.le _), one_mul] at hL
  refine (mul_le_mul_of_nonneg_left hL (rpow_nonneg hx.le t)).trans_eq ?_
  rw [← rpow_add hx, show t + (u - t) = u by ring]

theorem primary_rate_upper {K : ℕ} (hK : 0 < K) (α : ι → ℝ) {ρ η ε : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 < η) (hη' : η ≤ 1)
    (hl : ∀ i, ρ + 8 * η ≤ α i) (hu : ∀ i, α i ≤ 1/2)
    (he : 3 * Fintype.card ι * η < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ L : ℝ in atTop,
      primaryRate K α ρ η L ≤ b * L ^ (-(∑ i, α i) + Fintype.card ι * ρ + ε) := by
  obtain ⟨_, b, _, hb, ht⟩ := primary_rate_order hK α hρ hη hη' hl hu
  have hp : rateExponent α ρ η < -(∑ i, α i) + Fintype.card ι * ρ + ε := by
    unfold rateExponent
    linarith
  refine ⟨b, hb, ?_⟩
  filter_upwards [ht, absorb_log_power ((K - 1) * (4 * Fintype.card ι)) hp] with L h1 h2
  exact h1.2.trans (mul_le_mul_of_nonneg_left h2 hb.le)

end BeyondBox.LocalTitchmarsh

end

/-!
# Comparison of the explicit logarithmic savings and failure scales
-/

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open Filter Real

theorem choices_le (K n : ℕ) : choices K n ≤ (2 : ℝ)^n := by
  have h : (∑ d ∈ range K, n.choose d) ≤ 2^n := by
    rw [← Nat.sum_range_choose]
    by_cases hk : K ≤ n + 1
    · exact sum_le_sum_of_subset (range_mono hk)
    · refine le_of_eq (sum_subset (range_mono (le_of_not_ge hk)) ?_).symm
      exact fun d _ hd => Nat.choose_eq_zero_of_lt (not_lt.mp (mt mem_range.mpr hd))
  unfold choices
  exact_mod_cast h

theorem failureRate_mem {ι : Type*} [Fintype ι] (K : ℕ) (J : ι → Fin 4 → ℕ) :
    failureRate K J ∈ Set.Icc (0 : ℝ) 1 := by
  have hn (i : ι) (r : Fin 4) : 0 ≤ (1 / 2 : ℝ) ^ (J i r) * choices K (J i r) :=
    mul_nonneg (by positivity) (choices_nonneg _ _)
  have hu (i : ι) (r : Fin 4) : (1 / 2 : ℝ) ^ (J i r) * choices K (J i r) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (choices_le K _) (by positivity :
      0 ≤ (1 / 2 : ℝ) ^ (J i r))).trans_eq ?_
    rw [← mul_pow]
    norm_num
  exact ⟨prod_nonneg fun i _ => prod_nonneg fun r _ => hn i r,
    prod_le_one₀ (fun i _ => prod_nonneg fun r _ => hn i r)
      (fun i _ => prod_le_one₀ (fun r _ => hn i r) (fun r _ => hu i r))⟩

variable {ι : Type*} [Fintype ι] {K : ℕ} {α : ι → ℝ} {ρ η : ℝ}

/-- The failure probability itself is needed as a lower bound on the error scale.
All constants and logarithmic powers on the left are fixed. -/
theorem dominates (hK : 0 < K) (hρ : 0 ≤ ρ) (hη : 0 < η) (hη' : η ≤ 1)
    (hl : ∀ i, ρ + 8 * η ≤ α i) (hu : ∀ i, α i ≤ 1/2) (d : ℕ)
    {u t : ℝ} (h : u < rateExponent α ρ η + t) :
    ∀ᶠ L : ℝ in atTop, L ^ u * (log L) ^ d ≤ primaryRate K α ρ η L * L ^ t := by
  obtain ⟨a, _, ha, _, ht⟩ := primary_rate_order hK α hρ hη hη' hl hu
  have hh := (isLittleO_log_rpow_rpow_atTop (d : ℝ) (sub_pos.mpr h)).bound ha
  filter_upwards [ht, hh, eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with L h1 h2 hL hlog
  have hx := zero_lt_one.trans_le hL
  rw [rpow_natCast, Real.norm_of_nonneg (pow_nonneg (log_nonneg hL) _),
    Real.norm_of_nonneg (rpow_nonneg hx.le _)] at h2
  have h3 : a * L ^ rateExponent α ρ η ≤ primaryRate K α ρ η L :=
    (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (rpow_nonneg hx.le _) (one_le_pow₀ hlog)) ha.le).trans h1.1
  refine (mul_le_mul_of_nonneg_left h2 (rpow_nonneg hx.le u)).trans ?_
  rw [mul_left_comm, ← rpow_add hx, show u + (rateExponent α ρ η + t - u) =
    rateExponent α ρ η + t by ring, rpow_add hx, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (rpow_nonneg hx.le _)

/-- The loss from the shortest permitted widths, and the secondary sieve with its
arbitrary fixed power of log log X, fit simultaneously into the comparison. -/
theorem secondary_savings [Nonempty ι] (hK : 0 < K) (hρ : 0 ≤ ρ)
    (hη : 0 < η) (hη' : η ≤ 1) (hl : ∀ i, ρ + 8 * η ≤ α i)
    (hu : ∀ i, α i ≤ 1/2) (D : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ P X : ℝ, 0 ≤ P → X ≤ P * L ^ (Fintype.card ι * D) →
      X * L ^ (-(10 + Fintype.card ι * (D + 2))) ≤ P * primaryRate K α ρ η L * L ^ (-η) ∧
      P * (L ^ (-(∑ i, α i) + Fintype.card ι * ρ + 2 * Fintype.card ι * η) * (log L) ^ d)
        ≤ P * primaryRate K α ρ η L * L ^ (-η / 2) := by
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have he := le_mul_of_one_le_left hη.le hn
  have hs : ∑ i, α i ≤ (Fintype.card ι : ℝ) * (1/2) := by
    simpa only [sum_const, nsmul_eq_mul, card_univ] using sum_le_sum (s := univ) fun i _ => hu i
  have h₁ : (Fintype.card ι : ℝ) * D + -(10 + Fintype.card ι * (D+2)) <
      rateExponent α ρ η + -η := by
    unfold rateExponent
    linarith [mul_nonneg (show (0 : ℝ) ≤ Fintype.card ι from Nat.cast_nonneg _) hρ]
  have h₂ : -(∑ i, α i) + Fintype.card ι * ρ + 2 * Fintype.card ι * η <
      rateExponent α ρ η + -η / 2 := by unfold rateExponent; linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), dominates hK hρ hη hη' hl hu 0 h₁,
    dominates hK hρ hη hη' hl hu d h₂] with L hL h1 h2
  intro P X hp hx
  rw [pow_zero, mul_one, rpow_add hL] at h1
  constructor
  · refine (mul_le_mul_of_nonneg_right hx (rpow_nonneg hL.le _)).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hp
  · rw [mul_assoc P (primaryRate _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left h2 hp

end BeyondBox.LocalTitchmarsh
