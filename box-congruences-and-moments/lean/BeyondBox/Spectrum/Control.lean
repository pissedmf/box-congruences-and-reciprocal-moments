module

public import BeyondBox.Spectrum.Interpolation

/-!
# Passing from a countable family of checks to uniform control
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

def tolerance (k : ℕ) : ℝ := 1/(k+1)
def base (k : ℕ) := 1+tolerance k

theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by unfold tolerance; positivity
theorem tolerance_small : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
theorem base_gt (k : ℕ) : 1 < base k := lt_add_of_pos_right _ (tolerance_pos k)
theorem base_le (k : ℕ) : base k ≤ 2 := by
  have h : tolerance k ≤ 1 := (div_le_one (by positivity : 0 < (k:ℝ)+1)).mpr
    (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  unfold base
  linarith

theorem restrictions (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, tolerance k ≤ 1/4 ∧
      1/2-ε < (1/2-2*tolerance k)/base k^3 ∧ (1/2+2*tolerance k)*base k^5 < 1/2+ε := by
  have h := tolerance_small
  have hb : Tendsto base atTop (𝓝 1) := by simpa only [add_zero] using! h.const_add 1
  have hl : Tendsto (fun k => (1/2-2*tolerance k)/base k^3) atTop (𝓝 (1/2)) := by
    simpa only [mul_zero,add_zero,sub_zero,one_pow,div_one,mul_one] using! ((h.const_mul 2).const_sub (1/2)).div (hb.pow 3) (by norm_num)
  have hu : Tendsto (fun k => (1/2+2*tolerance k)*base k^5) atTop (𝓝 (1/2)) := by
    simpa only [mul_zero,add_zero,sub_zero,one_pow,div_one,mul_one] using! ((h.const_mul 2).const_add (1/2)).mul (hb.pow 5)
  exact (h.eventually (ge_mem_nhds (by norm_num))).and
    ((hl.eventually (lt_mem_nhds (by linarith))).and (hu.eventually (gt_mem_nhds (by linarith))))

theorem control {S : ℕ → ℝ}
    (h : ∀ k : ℕ, ∀ neg : Bool, ∃ T, Fits (base k) S T ∧
      Checks x (base k) (tolerance k) neg T) : Controls x S := by
  intro neg ε he
  obtain ⟨k,hk,hl,hu⟩ := (restrictions he).exists
  obtain ⟨T,hf,hc⟩ := h k neg
  filter_upwards [interpolate (base_gt k) (base_le k) (tolerance_pos k) hk hf hc]
    with N hn p hp hq hs
  obtain ⟨ha,hb⟩ := hn p hp hq hs
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem Controls.weaken {S T : ℕ → ℝ} (h : Controls x S) (he : T ≤ᶠ[atTop] S) :
    Controls x T := by
  intro neg ε hp
  filter_upwards [h neg ε hp,he] with N hn hl p ht hs hb
  exact hn p ht hs (hb.trans hl)

end Spectrum

end BeyondBox.Pairs
