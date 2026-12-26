module

public import BeyondBox.Dilation.Cutoff

/-!
# Simultaneous average variation for a finite family of cutoffs
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Divisor BeyondBox.Pairs.Fourier
open scoped ContDiff Topology

namespace Dilation

variable {A B C D X δ t l q k K c u ε : ℝ} {r : ℚ} {Y i n : ℕ} {S : Finset ℕ}

variable {F : ℝ → ℝ} {L h s z : ℝ} {T : Finset (ℝ → ℝ)} {w : ℕ}

def smooth (F : ℝ → ℝ) (X t : ℝ) (w : ℕ) :=
  ∑ i ∈ w.divisors, F (-log X + log i + t)

def variation (F : ℝ → ℝ) (X t : ℝ) (w : ℕ) :=
  |smooth F X t w - smooth F X 0 w|

theorem complexify (F : ℝ → ℝ) (X t : ℝ) (w : ℕ) :
    variation F X t w =
      ‖value (Fourier.translate (Complex.ofReal ∘ F) t) w (-log X)‖ := by
  have he : value (Fourier.translate (Complex.ofReal ∘ F) t) w (-log X) =
      ((smooth F X t w - smooth F X 0 w:ℝ):ℂ) := by
    simp only [value,Fourier.translate,smooth,Function.comp_apply,add_zero,← sum_sub_distrib,
      Complex.ofReal_sum,Complex.ofReal_sub]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  rfl

theorem varies (m : Mertens) (a : Tail.Mean) (hδ : 0 < δ) (hl : δ ≤ 1/2)
    (hd : 0 ≤ D) (hc : 0 < c) (hf : Test F) (t : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ u,
      ∑ w ∈ sample r u c X D, variation F X t w ≤ ε * X := by
  have hh : HasCompactSupport (Complex.ofReal ∘ F) := hf.support.comp_left Complex.ofReal_zero
  have hg : ContDiff ℝ ∞ (Complex.ofReal ∘ F) := Complex.ofRealCLM.contDiff.comp hf.smooth
  simp only [complexify]
  exact shift m a hδ hl hd hc hh hg t hε

def penalty (T : Finset (ℝ → ℝ)) (X t : ℝ) (w : ℕ) :=
  ∑ F ∈ T, variation F X t w

theorem together (m : Mertens) (a : Tail.Mean) (hδ : 0 < δ) (hl : δ ≤ 1/2)
    (hd : 0 ≤ D) (hc : 0 < c) (ht : ∀ F ∈ T, Test F) (t : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ u,
      ∑ w ∈ sample r u c X D, penalty T X t w ≤ ε * X := by
  have hh := (eventually_all_finset T).mpr fun F hF =>
    varies m a hδ hl hd hc (ht F hF) t (show 0 < ε/(T.card+1) by positivity)
  filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with X he hx
  intro r hw u
  unfold penalty
  rw [sum_comm]
  refine (sum_le_card_nsmul T _ _ (fun F hF => he F hF r hw u)).trans ?_
  rw [nsmul_eq_mul,← mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by nlinarith)) hx.le

end Dilation

end BeyondBox.Pairs
