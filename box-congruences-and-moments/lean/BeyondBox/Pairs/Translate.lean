module

public import BeyondBox.Pairs.Schwartz

/-!
# The Fourier zero for a translated difference
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter MeasureTheory
open scoped Topology

namespace Fourier

open scoped SchwartzMap FourierTransform ContDiff

def translate (F : ℝ → ℂ) (b x : ℝ) := F (x+b) - F x

def modulate (W : ℝ → ℂ) (b t : ℝ) := W t * (wave (t*b) - 1)

variable {F : ℝ → ℂ} {W : 𝓢(ℝ,ℂ)} (b : ℝ)

theorem modulated (x t : ℝ) : integrand (modulate W b) x t =
    integrand W (x+b) t - integrand W x t := by
  simp only [integrand,modulate,mul_add,wave_add]
  ring

theorem Inverts.translated (h : Inverts F W) : Inverts (translate F b) (modulate W b) := by
  intro x
  refine ((h (x+b)).sub (h x)).congr fun a => ?_
  have hc (y) : Continuous (integrand W y) := by unfold integrand wave; fun_prop
  simp only [modulated,intervalIntegral.integral_sub
    ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]

theorem linear (t : ℝ) : ‖wave (t*b) - 1‖ ≤ |t| * |b| := by
  rw [wave,mul_comm _ Complex.I,← abs_mul,← norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem exists_transform (hc : HasCompactSupport F) (hd : ContDiff ℝ ∞ F) :
    ∃ D C, Transform (translate F b) D C := by
  obtain ⟨W,hW⟩ := scaled hc hd
  let A := SchwartzMap.seminorm ℂ 0 0 W
  let B := SchwartzMap.seminorm ℂ (10080+1) 0 W
  have ha : 0 ≤ A := apply_nonneg _ _
  have hb : 0 ≤ B := apply_nonneg _ _
  refine ⟨modulate W b,1 + A*|b| + 2*B,⟨by positivity,by unfold modulate wave; fun_prop,
    ?_,?_,hW.translated b⟩⟩
  · intro t
    have h : ‖W t‖ ≤ A := by simpa [A] using W.norm_pow_mul_le_seminorm ℂ 0 t
    rw [modulate,norm_mul]
    refine (mul_le_mul h (linear b t) (norm_nonneg _) ha).trans ?_
    rw [mul_comm |t|,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · intro t ht
    have h : |t|^(10080+1 : ℕ) * ‖W t‖ ≤ B := by
      rw [← norm_eq_abs]; exact W.norm_pow_mul_le_seminorm ℂ _ t
    have h' : ‖wave (t*b) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [abs_wave,norm_one]; norm_num
    have : 0 < |t| := by linarith
    rw [modulate,norm_mul,le_div_iff₀ (by positivity),mul_comm,← mul_assoc]
    exact (mul_le_mul h h' (norm_nonneg _) hb).trans (by nlinarith [abs_nonneg b])

end Fourier

end BeyondBox.Pairs
