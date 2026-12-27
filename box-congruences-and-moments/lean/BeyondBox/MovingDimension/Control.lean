module

public import BeyondBox.MovingDimension.Interpolation

/-!
# Removing the fixed tolerances and using the exact list size
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Real BeyondBox.Pairs.Spectrum BeyondBox.SelbergArc
open scoped Classical

namespace BeyondBox.MovingDimension

open scoped Topology ENNReal

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ}
variable {N M i j m : ℕ} {μ t θ ε D d K c C A γ δ p q u v x y a b r : ℝ}

def SideControl (s : ℕ → Finset ι) (ξ : ι → ℝ) (y : ℝ) (S : ℕ → ℝ) :=
  ∀ neg : Bool, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ 1/4 → p⁻¹ ≤ S N →
    |side s ξ y neg N p / ((s N).card*p) - 1| < ε

private theorem renormalize {n F M : ℝ} (he : 0 < ε) (hc : 0 < c)
    (hn : 0 < n) (hp : 0 < p)
    (hm : (1-ε/4)*c*n^2 ≤ M ∧ M ≤ (1+ε/4)*c*n^2)
    (hl : (1-1/2)*c*n^2 ≤ M) (hF : |F/(2*c)/(n^2*p)-1/2| < ε/8) :
    |F/(M*p)-1| < ε := by
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hl
  rw [show F/(2*c)/(n^2*p)-1/2 = (F-c*n^2*p)/(2*c*n^2*p) by field_simp,
    abs_div,abs_of_pos (by positivity : 0 < 2*c*n^2*p),div_lt_iff₀ (by positivity),abs_lt] at hF
  rw [show F/(M*p)-1 = (F-M*p)/(M*p) by field_simp,abs_div,
    abs_of_pos (by positivity : 0 < M*p),div_lt_iff₀ (by positivity),abs_lt]
  constructor <;> linarith only [hF,mul_le_mul_of_nonneg_right hm.1 hp.le,
    mul_le_mul_of_nonneg_right hm.2 hp.le,mul_le_mul_of_nonneg_right hl (mul_pos he hp).le]

theorem of_grids {S : ℕ → ℝ} (hs : Monotone s) (hc : 0 < c) (hcard : Growth s c)
    (h : ∀ k : ℕ, ∀ neg : Bool, ∃ T, Fits (base k) S T ∧
      Grid s ξ y (base k) (tolerance k) c neg T) : SideControl s ξ y S := by
  intro neg ε he
  obtain ⟨k,hk,hl,hu⟩ := (restrictions (by positivity : 0 < ε/8)).exists
  obtain ⟨T,hf,hg⟩ := h k neg
  filter_upwards [hg.interpolate hs hc hcard (base_gt k) (base_le k) (tolerance_pos k) hk hf,
      hcard.eventually_bounds hc (by positivity : 0 < ε/4),
      hcard.eventually_bounds hc (by norm_num : (0:ℝ) < 1/2),eventually_gt_atTop 0]
    with N hn hm hh hN p hp hq hw
  obtain ⟨ha,hb⟩ := hn p hp hq hw
  exact renormalize he hc (by positivity : 0 < (N:ℝ)) hp hm hh.1
    (abs_lt.mpr ⟨by linarith,by linarith⟩)

def AllWidths (s : ℕ → Finset ι) (ξ : ι → ℝ) (y t : ℝ) :=
  ∀ K : ℝ, 0 < K → SideControl s ξ y (window K t)

theorem all_widths {ν : OuterMeasure ℝ}
    (h : ∀ K : ℝ, 0 < K →
      ∀ᵐ y ∂ν, y ∈ Set.Ico (0:ℝ) 1 → SideControl s ξ y (window K t)) :
    ∀ᵐ y ∂ν, y ∈ Set.Ico (0:ℝ) 1 → AllWidths s ξ y t := by
  have he := ae_all_iff.mpr fun k : ℕ => h ((k:ℝ)+1) (by positivity)
  filter_upwards [he] with y hy hu K _ neg ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt K
  filter_upwards [hy k hu neg ε hε] with N hn p hp hq hw
  exact hn p hp hq (hw.trans (mul_le_mul_of_nonneg_right
    (by linarith : K ≤ (k:ℝ)+1) (by positivity)))

end BeyondBox.MovingDimension
