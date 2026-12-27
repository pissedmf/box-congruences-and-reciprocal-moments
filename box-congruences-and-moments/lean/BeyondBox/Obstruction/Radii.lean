module

public import BeyondBox.MetricLaw.Uniform

/-!
# The critical rational approximation radius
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

def nu (t : ℝ) := 1+2/t

def radius (t : ℝ) : ℝ := 1/(4*10^nu t)

theorem radius_pos (t : ℝ) : 0 < radius t := by unfold radius; positivity

theorem nu_gt (ht : 0 < t) (ht' : t < 2) : 2 < nu t := by
  have : 1 < 2/t := (lt_div_iff₀ ht).mpr (by linarith)
  unfold nu
  linarith

theorem nu_anti (hs : 0 < s) (hst : s < t) : nu t < nu s :=
  add_lt_add_right (div_lt_div_of_pos_left (by norm_num) hs hst) _

theorem identity (ht : 0 < t) : nu t * dim t = 2 := by
  unfold nu dim
  field_simp
  ring

theorem dim_mono (hs : 0 < s) (hst : s < t) : dim s < dim t := by
  have ht := hs.trans hst
  simp only [dim]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

def sample (t : ℝ) (n : ℕ) := ⌊(10*(n:ℝ))^t⁻¹⌋₊

theorem samples (ht : 0 < t) : Tendsto (sample t) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (inv_pos.mpr ht)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 10)))

theorem sample_bounds (ht : 0 < t) (ht' : t < 2) (hn : 0 < n) :
    0 < sample t n ∧ 5/2*(n:ℝ) ≤ (sample t n:ℝ)^t ∧
    (sample t n:ℝ)^2*(sample t n:ℝ)^t ≤ 10^nu t * (n:ℝ)^nu t := by
  let y := (10*(n:ℝ))^t⁻¹
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hy : 1 ≤ y := Real.one_le_rpow (by linarith) (by positivity)
  have hN := (Nat.one_le_floor_iff y).mpr hy
  have hN' : 1 ≤ (⌊y⌋₊:ℝ) := by exact_mod_cast hN
  refine ⟨hN,?_,?_⟩
  · have hv := rpow_le_rpow (by positivity : 0 ≤ y)
      (by linarith [Nat.lt_floor_add_one y] : y ≤ 2*(⌊y⌋₊:ℝ)) ht.le
    rw [show y^t=10*n by exact rpow_inv_rpow (by positivity) ht.ne',
      mul_rpow (by norm_num) (by positivity)] at hv
    have he := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht'.le
    rw [rpow_two] at he
    change _ ≤ (⌊y⌋₊:ℝ)^t
    nlinarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (⌊y⌋₊:ℝ)^t)]
  · have hv := rpow_le_rpow (by positivity : 0 ≤ (⌊y⌋₊:ℝ)) (Nat.floor_le (by linarith : 0 ≤ y))
      (by positivity : (0:ℝ) ≤ 2+t)
    rw [rpow_add (by linarith) 2 t,rpow_two] at hv
    have her : t⁻¹*(2+t) = nu t := by unfold nu; field_simp; ring
    unfold y at hv
    rw [← rpow_mul (by positivity),her,mul_rpow (by norm_num : (0:ℝ) ≤ 10) (by positivity : (0:ℝ) ≤ n) (z:=nu t)] at hv
    exact hv

end Spectrum

end BeyondBox.Pairs
