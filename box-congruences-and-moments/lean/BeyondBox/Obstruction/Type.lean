module

public import BeyondBox.Obstruction.Annulus

/-!
# Identifying the irrationality exponent from the scale laws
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

def recurs (x : ℝ) (r : ℕ → ℝ) := ∃ᶠ n : ℕ in atTop, ∃ A : ℤ,
  Nat.Coprime n A.natAbs ∧ |x - A / (n:ℝ)| ≤ r n

def precise (x k : ℝ) := ∃ᶠ n : ℕ in atTop, ∃ A : ℤ,
  Nat.Coprime n A.natAbs ∧ |x - A / (n:ℝ)| < (n:ℝ)^(-k)

def exponent (x : ℝ) := sSup {k | precise x k}

def lowerType (x a : ℝ) := ∀ k : ℝ, k < a → precise x k

theorem obstruction (ht : 0 < t) (ht' : t < 2)
    (h : recurs x (fun n => radius t * (n:ℝ)^(-nu t))) : ¬Centered x t := by
  intro hc
  have he : ∃ᶠ N : ℕ in atTop, centered x t 1 N = centered x t 2 N := by
    refine (samples ht).frequently ((h.and_eventually (eventually_gt_atTop 0)).mono ?_)
    rintro n ⟨⟨A,_,ha⟩,hn⟩
    exact empty ht ht' hn ha
  have hf := tendsto_nhds_unique_of_frequently_eq (hc 1 (by norm_num)) (hc 2 (by norm_num)) he
  norm_num at hf

theorem power_gap (h : a < b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-b) < c*(n:ℝ)^(-a) := by
  have hd := (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hd.eventually (eventually_gt_atTop c⁻¹),eventually_gt_atTop 0] with n hn hN
  have hp : 0 < (n:ℝ) := by positivity
  change c⁻¹ < (n:ℝ)^(b-a) at hn
  rw [rpow_sub hp] at hn
  rw [rpow_neg hp.le,rpow_neg hp.le]
  field_simp at hn ⊢
  linarith

theorem precise.fails (h : precise x a) (ht : 0 < t) (ht' : t < 2) (ha : nu t < a) :
    ¬Centered x t := by
  refine obstruction ht ht' ((h.and_eventually (power_gap ha (radius_pos t))).mono ?_)
  rintro n ⟨⟨A,hA,hx⟩,hn⟩
  exact ⟨A,hA,(hx.trans hn).le⟩

def below (x t : ℝ) := ∀ s : ℝ, 0 < s → s < t → lawAt x s

def above (x t : ℝ) := ∀ s : ℝ, t < s → s < 2 → ¬Centered x s

theorem lowerType.above (h : lowerType x (nu t)) (ht : 0 < t) :
    Spectrum.above x t := by
  intro s hs hs'
  obtain ⟨a,ha,hb⟩ := exists_between (nu_anti ht hs)
  exact (h a hb).fails (ht.trans hs) hs' ha

theorem below.exponent_le (h : below x t) (ht : 0 < t) (ht' : t < 2)
    (ha : precise x a) : a ≤ nu t := by
  by_contra! he
  have hh : 0 < a-1 := by linarith [nu_gt ht ht']
  have hu : 2/(a-1) < t := by
    unfold nu at he
    rw [div_lt_iff₀ hh]
    nlinarith [(div_lt_iff₀ ht).mp (by linarith : 2/t < a-1)]
  obtain ⟨s,hs,hs'⟩ := exists_between hu
  have hs0 := lt_trans (by positivity) hs
  have hl : nu s < a := by
    unfold nu
    have : 2/s < a-1 := (div_lt_iff₀ hs0).mpr (by nlinarith [(div_lt_iff₀ hh).mp hs])
    linarith
  exact ha.fails hs0 (hs'.trans ht') hl (h s hs0 hs').center

theorem lowerType.exact (h : lowerType x (nu t)) (ht : 0 < t) (ht' : t < 2)
    (hb : below x t) : exponent x = nu t := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_,h _ (nu_gt ht ht')⟩ (fun _ ha => hb.exponent_le ht ht' ha) ?_
  intro a ha
  obtain ⟨k,hk,hk'⟩ := exists_between ha
  exact ⟨k,h k hk',hk⟩

end Spectrum

end BeyondBox.Pairs
