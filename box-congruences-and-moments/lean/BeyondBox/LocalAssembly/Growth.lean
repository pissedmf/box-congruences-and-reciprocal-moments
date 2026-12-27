module

public import BeyondBox.LocalAssembly.Sieve

/-!
# Logarithmic length after rounding, and a largest variable even when the modulus is one
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.SiftTuples Real Filter

variable {ι : Type*} [Fintype ι] {Q : ℕ} {I : ι → Segment} {M α : ι → ℝ} {D L η : ℝ}

structure Wide (Q : ℕ) (M : ι → ℝ) (I : ι → Segment) : Prop where
  realWidth : ∀ i, 1 ≤ (I i).width
  count : ∀ i, 1 ≤ width Q I i
  logCount : ∀ i, log (base Q M i) / 2 ≤ log (width Q I i)

theorem wide_eventually (α : ι → ℝ) (D : ℝ) (hη : 0 < η) (ha : ∀ i, η ≤ α i) :
    ∀ᶠ L : ℝ in atTop, ∀ {Q : ℕ} {M : ι → ℝ} {I : ι → Segment},
      Sizes Q M α I D → log (scale Q M) = L → Wide Q M I := by
  filter_upwards [eventually_ge_atTop 2, log_small hη (D+1) (show (0:ℝ) < 1/2 by norm_num)]
    with L hL hlog
  intro Q M I h hl
  have hl₁ : 1 ≤ L := by linarith
  have hl₀ : 0 < L := by linarith
  have hh (i : ι) : 1 ≤ (I i).width ∧ 1 ≤ (I i).count ∧
      log (M i) / 2 ≤ log (I i).count := by
    have hg := h.growth i
    rw [hl] at hg
    have hm := h.positive i
    have hu := h.long i
    rw [hl] at hu
    have ht : 2 * exp (log (M i) / 2) ≤ (I i).width := by
      refine le_trans ?_ hu
      rw [← log_le_log_iff (by positivity) (by positivity),
        log_mul (by norm_num) (exp_pos _).ne', log_exp,
        log_mul hm.ne' (by positivity), log_rpow hl₀]
      linarith [log_le_log (show (0:ℝ) < 2 by norm_num) hL,
        (rpow_le_rpow_of_exponent_le hl₁ (ha i)).trans hg]
    have hv : 1 ≤ exp (log (M i) / 2) :=
      one_le_exp (by linarith [rpow_pos_of_pos hl₀ (α i)])
    have hw : exp (log (M i) / 2) ≤ (I i).count :=
      by linarith [(abs_le.mp (I i).count_width_gap).1]
    exact ⟨by linarith, hv.trans hw,
      (le_log_iff_exp_le (by linarith [exp_pos (log (M i) / 2)])).mpr hw⟩
  refine ⟨fun i => (hh i).1, ?_, ?_⟩
  · rintro (_|i)
    · exact Nat.one_le_cast.mpr h.modulus
    · exact (hh i).2.1
  · rintro (_|i)
    · change log Q / 2 ≤ log Q
      linarith [log_nonneg (Nat.one_le_cast.mpr h.modulus)]
    · exact (hh i).2.2

def divisor (k : ℕ) : ℝ := 2 * ((k:ℝ) + 1)

theorem divisor_pos (k : ℕ) : 0 < divisor k := by unfold divisor; positivity

theorem Wide.dominant (w : Wide Q M I) (h : Sizes Q M α I D)
    (hL : log (scale Q M) = L) :
    ∃ l, L / divisor (Fintype.card ι) ≤ log (width Q I l) := by
  obtain ⟨l, _, hm⟩ := exists_max_image (univ : Finset (Option ι))
    (fun i => log (base Q M i)) univ_nonempty
  have hu : ∑ i, log (base Q M i) ≤ ∑ _i : Option ι, log (base Q M l) :=
    sum_le_sum hm
  rw [← log_prod (fun i _ => (base_positive h i).ne'), base_product, hL, sum_const,
    card_univ, Fintype.card_option, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hu
  refine ⟨l, (div_le_iff₀ (divisor_pos _)).mpr (hu.trans ?_)⟩
  unfold divisor
  nlinarith [mul_le_mul_of_nonneg_left (w.logCount l)
    (show 0 ≤ (Fintype.card ι:ℝ) + 1 by positivity)]

theorem Wide.side (w : Wide Q M I) (h : Sizes Q M α I D)
    (hL : log (scale Q M) = L) (i : ι) : L ^ α i / 2 ≤ log (width Q I (some i)) := by
  rw [← hL]
  exact (div_le_div_of_nonneg_right (h.growth i) (by norm_num)).trans (w.logCount (some i))

end BeyondBox.LocalAssembly
