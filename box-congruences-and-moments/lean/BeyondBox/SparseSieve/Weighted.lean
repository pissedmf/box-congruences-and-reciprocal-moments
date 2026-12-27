module

public import BeyondBox.SparseSieve.Logs

/-!
# A weighted lower linear sieve for three distinct prime factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real BeyondBox.Pairs.PrimeBins

variable {ι : Type}

private theorem marked_ranges {D : ℝ} (hD : 1 < D)
    {p : ℕ} (h : p ∈ band (log D)) :
    exp (ρ * log D) ≤ p ∧ exp ((3/10) * log D) ≤ D / p ∧
      log (D / p) / log (exp (ρ * log D)) ≤ 3 ∧ 1 < D / p := by
  obtain ⟨hp,h₁,h₂⟩ := mem_band.mp h
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hd : 0 < D := zero_lt_one.trans hD
  have hL := log_pos hD
  have hl : 0 < ρ * log D := mul_pos (by norm_num [ρ]) hL
  have he : exp ((3/10) * log D) ≤ D / p := by
    rw [← le_log_iff_exp_le (div_pos hd hp'),log_div hd.ne' hp'.ne']
    unfold β at h₂
    linarith
  refine ⟨(le_log_iff_exp_le hp').mp h₁,he,?_,
    (one_lt_exp_iff.mpr (by positivity)).trans_le he⟩
  rw [log_exp,div_le_iff₀ hl,log_div hd.ne' hp'.ne']
  unfold ρ at *
  linarith

private theorem marked_main {D : ℝ} (hD : 1 < D)
    {p : ℕ} (h : p ∈ band (log D)) (Y : ℝ) :
    mark (log p / log D) * (Y / p * 2 / log (D/p) * (1 + 1/1000)) =
      (Y * 2 / log D * (1 + 1/1000)) * ((p:ℝ)⁻¹ * kernel (log p / log D)) := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_band.mp h).1.pos
  have hd : 0 < D := zero_lt_one.trans hD
  have hL := log_pos hD
  have ht := (between (Set.Ico_subset_Icc_self (in_band hL h))).2
  have hs := sub_pos.mpr ht
  have hx := sub_pos.mpr ((div_lt_one hL).mp ht)
  rw [kernel,log_div hd.ne' hp.ne']
  field_simp

private theorem marked_total (hu : UpperSieve) (hm : Mertens) :
    ∃ Z : ℝ, ∀ {ι : Type} (s : Finset ι) (Q : ι → ℕ) (Y D : ℝ),
      (∀ i ∈ s, 0 < Q i) → 0 ≤ Y → 1 < D → 1000 ≤ log D →
      Z ≤ exp (ρ * log D) → Z ≤ exp ((3/10)*log D) →
      (∑ p ∈ band (log D), mark (log p / log D) *
        ((sift (s.filter fun i => p ∣ Q i) Q (exp (ρ * log D))).card : ℝ)) ≤
      Y * 2 / log D * (1 + 1/1000) * (2202/10000 + 1/10000) + 2 * cost s Q Y D 1 := by
  obtain ⟨Z,hZ⟩ := hu.relax (1/1000) (by norm_num)
  refine ⟨Z, ?_⟩
  intro α s Q Y D hq hY hD hL hz hd
  have hpos := log_pos hD
  have hρ : 1 < exp (ρ * log D) :=
    one_lt_exp_iff.mpr (mul_pos (by norm_num [ρ]) hpos)
  let C := Y * 2 / log D * (1 + 1/1000)
  have hC : 0 ≤ C := by unfold C; positivity
  have hb := mul_le_mul_of_nonneg_left (band_integral hm hL) hC
  have hc := sum_marked_cost s Q Y (zero_lt_one.trans hD).le (band (log D))
    (fun _ h => (mem_band.mp h).1.pos)
    (level_multiplicity _ hD (fun _ h => ⟨(mem_band.mp h).1,(mem_band.mp h).2.1⟩))
  refine le_trans ?_ (add_le_add hb hc)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨h₁,h₂,h₃,h₄⟩ := marked_ranges hD hp
  have hpr := (mem_band.mp hp).1
  have h' := hZ (s.filter fun i => p ∣ Q i) Q (Y/p) (D/p) (exp (ρ * log D)) p
    (fun _ hi => hq _ (mem_filter.mp hi).1) (by positivity) hz hρ
    (hd.trans h₂) h₃ h₄ hpr.pos (rough_prime hpr h₁)
  obtain ⟨hl,hu'⟩ := mark_bounds hpos hp
  refine le_trans (mul_le_mul_of_nonneg_left h' hl) ?_
  rw [mul_add, marked_main hD hp]
  exact add_le_add le_rfl (mul_le_of_le_one_left (cost_nonneg _ _ _ _ _) hu')

/-- A concrete margin, with one remainder budget for all marked lists. -/
theorem weighted_sieve (hl : LowerSieve) (hu : UpperSieve) (hm : Mertens) :
    ∃ L₀ : ℝ, ∀ {ι : Type} (s : Finset ι) (Q : ι → ℕ) (Y D : ℝ),
      (∀ i ∈ s, 0 < Q i) → 0 ≤ Y → 1 < D → L₀ ≤ log D →
      (∀ i ∈ s, log (Q i) ≤ (227/100) * log D) →
      Y * 2 / log D / 300 - 3 * cost s Q Y D 1 ≤ ((candidates s Q (log D)).card : ℝ) := by
  obtain ⟨Z,hZ⟩ := marked_total hu hm
  obtain ⟨V,hV⟩ := hl (1/1000) (by norm_num)
  refine ⟨max 1000 (max (4 * Z) (4 * V)), ?_⟩
  intro α s Q Y D hq hY hD hL hs
  obtain ⟨h₁,h₂,h₃⟩ := (show 1000 ≤ log D ∧ 4*Z ≤ log D ∧ 4*V ≤ log D from
    by simpa [max_le_iff] using hL)
  have hd := log_pos hD
  have hρ : 1 < exp (ρ * log D) :=
    one_lt_exp_iff.mpr (mul_pos (by norm_num [ρ]) hd)
  have hh := add_one_le_exp (ρ * log D)
  have hu' := hZ s Q Y D hq hY hD h₁ (by unfold ρ at *; linarith)
    (by linarith [add_one_le_exp ((3/10) * log D)])
  have hlog : log D / log (exp (ρ * log D)) = 1/ρ := by
    rw [log_exp]
    have : 0 < ρ := by norm_num [ρ]
    field_simp
  have hl' := hV s Q Y D (exp (ρ * log D)) 1 hq hY
    (by unfold ρ at *; linarith) hρ (by rw [hlog]; norm_num [ρ])
    (by rw [hlog]; norm_num [ρ]) hD one_pos (rough_one _)
  rw [hlog] at hl'
  have hc := mul_le_mul_of_nonneg_left hl' c₀_bound.1.le
  have hp := mul_le_mul_of_nonneg_left margin (show 0 ≤ Y * 2 / log D by positivity)
  have he := mul_le_of_le_one_left (cost_nonneg s Q Y D 1) c₀_bound.2.le
  refine le_trans ?_ (charge s Q hd hq hs)
  linarith only [hu',hc,hp,he]

end BeyondBox.SparseSieve
