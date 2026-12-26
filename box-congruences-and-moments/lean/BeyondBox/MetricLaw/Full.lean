module

public import BeyondBox.MetricLaw.Fits

/-!
# Every logarithmic excess above the square of the logarithm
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

theorem all_log :
    ∀ᵐ x ∂volume, x ∈ Set.Ico (0:ℝ) 1 → ∀ ε : ℝ, 0 < ε → All x (allowance ε) := by
  have he := ae_all_iff.mpr fun j : ℕ => ae_all_iff.mpr fun k : ℕ =>
    log_control (by positivity : 0 < (j:ℝ)+1) (tolerance_pos k)
  filter_upwards [he] with x hx hu ε hε K hK
  obtain ⟨j,hj⟩ := exists_nat_gt K
  obtain ⟨k,hk⟩ := (tolerance_small.eventually (ge_mem_nhds hε)).exists
  refine (hx j k hu).weaken ?_
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ))] with N hn
  change 1 ≤ log N at hn
  change tolerance k ≤ ε at hk
  have ht := rpow_le_rpow_of_exponent_le hn (add_le_add_right hk 2)
  have hp : 0 < log N := by linarith
  have hh : K ≤ j+1 := by linarith
  unfold allowance
  gcongr

theorem normalize (hn : 2 ≤ N) (hw : 4*b ≤ ε*N) (hb : 0 ≤ b) (hp : 0 < p)
    (he : 0 < ε) (h : |x/(N^2*p) - b/2| < ε/8) :
    |x/(P N*p) - b| < ε := by
  have hn' : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  have h₀ : (0:ℝ) < N := by linarith
  have hP : (N:ℝ)^2/4 ≤ P N := by rw [P_eq]; nlinarith
  have hP' : 0 < P N := (by positivity : 0 < (N:ℝ)^2/4).trans_le hP
  rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)] at h ⊢
  have hh := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (N:ℝ)*p)
  have hv := mul_le_mul_of_nonneg_right hP (mul_pos he hp).le
  have ha := mul_nonneg hb (mul_pos h₀ hp).le
  rw [P_eq] at hv ⊢
  constructor <;> linarith

def cutoff (a b : ℝ) := (32*(1+max |a| |b|))⁻¹

theorem small_room (hp : 0 < p) (hl : p ≤ cutoff a b) : Room a b p := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  rw [cutoff,← one_div,le_div_iff₀ (by positivity)] at hl
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left |a| |b|) hp.le
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right |a| |b|) hp.le
  unfold Room
  rw [abs_mul,abs_mul,abs_of_pos hp]
  refine ⟨?_,?_,?_⟩ <;> nlinarith

end Spectrum

end BeyondBox.Pairs
