module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite positive Euler integrals used in the archimedean factor
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped ENNReal

def eulerWeight (a b d z u : ℝ) :=
  u ^ (a - 1) * (1 - u) ^ (b - 1) * (1 - z * u) ^ (-d)

def eulerIntegral (a b d z : ℝ) :=
  ∫ u in Ioo (0 : ℝ) 1, eulerWeight a b d z u

variable {a b z : ℝ}

private theorem beta_left (ha : 0 < a) (b : ℝ) :
    IntervalIntegrable (fun u : ℝ => u ^ (a - 1) * (1 - u) ^ (b - 1)) volume 0 (1 / 2) := by
  apply IntervalIntegrable.mul_continuousOn
  · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  apply continuousOn_of_forall_continuousAt
  intro u hu
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
  exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by linarith [hu.2]))

private theorem beta_full (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u : ℝ => u ^ (a - 1) * (1 - u) ^ (b - 1)) volume 0 1 := by
  refine (beta_left ha b).trans ?_
  rw [IntervalIntegrable.iff_comp_neg]
  convert ((beta_left hb a).comp_add_right 1).symm using 1
  · funext u
    rw [mul_comm]
    congr 2 <;> ring
  · norm_num
  · norm_num

theorem euler_integrable (ha : 0 < a) (hb : 0 < b) (d : ℝ) (hz : z ∈ Ico (0 : ℝ) 1) :
    IntegrableOn (eulerWeight a b d z) (Ioo 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  unfold eulerWeight
  apply (beta_full ha hb).mul_continuousOn
  apply continuousOn_of_forall_continuousAt
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have hu' : z * u < 1 := (mul_le_of_le_one_right hz.1 hu.2).trans_lt hz.2
  exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (sub_pos.mpr hu').ne')

theorem euler_positive (a b d : ℝ) (hz : z ∈ Ico (0 : ℝ) 1)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < eulerWeight a b d z u := by
  have hz' : 0 < 1 - z * u :=
    sub_pos.mpr ((mul_le_of_le_one_right hz.1 hu.2.le).trans_lt hz.2)
  have h := sub_pos.mpr hu.2
  have h' := hu.1
  unfold eulerWeight
  positivity

theorem euler_evaluation (ha : 0 < a) (hb : 0 < b) (d : ℝ) (hz : z ∈ Ico (0 : ℝ) 1) :
    0 < eulerIntegral a b d z ∧
    (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (eulerWeight a b d z u)) =
      ENNReal.ofReal (eulerIntegral a b d z) := by
  have hi := euler_integrable ha hb d hz
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 1)] eulerWeight a b d z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (euler_positive a b d hz hu).le
  refine ⟨?_, (ofReal_integral_eq_lintegral_ofReal hi hn).symm⟩
  rw [eulerIntegral, setIntegral_pos_iff_support_of_nonneg_ae hn hi,
    inter_eq_self_of_subset_right (show Ioo (0 : ℝ) 1 ⊆ Function.support (eulerWeight a b d z)
      from fun _ hu => (euler_positive a b d hz hu).ne')]
  simp

end BeyondBox.SymmetricCover
