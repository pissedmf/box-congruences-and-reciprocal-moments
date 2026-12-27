module

public import BeyondBox.BranchFactors.Pack
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bounding the admissible heights and the cost of each dyadic interval
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BranchFactors

variable {τ : Type*} {h W : τ → ℝ} {z C T H D : ℝ}

/-- A convenient logarithm-free form of the height comparison. -/
def Lower (h W : τ → ℝ) (z C : ℝ) (T : ℝ) (t : τ) : Prop :=
  (h t / T) ^ z ≤ C * W t

/-- A power envelope for admissible heights, obtained before summing the
dyadic bounds. The exponent depends only on z. -/
theorem height_envelope (hv : Pointwise h W) (hz : 2 < z) (hc : 0 < C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ T : ℝ in atTop,
      ∀ t, 1 ≤ h t → Lower h W z C T t → h t ≤ T ^ D := by
  let η := (z-2)/2
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨A,ha,hp⟩ := hv η hη
  let D := (z+1)/η
  have hd : 1 ≤ D := (one_le_div hη).mpr (by unfold η; linarith)
  refine ⟨D,hd,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (C*A)] with T ht hca
  intro t hh hb
  have hpT : 0 < T := by linarith
  have hpH : 0 < h t := by linarith
  unfold Lower at hb
  rw [div_rpow hpH.le hpT.le,div_le_iff₀ (by positivity)] at hb
  have hl : h t ^ η ≤ T ^ (z+1) := by
    apply le_of_mul_le_mul_right _ (show 0 < h t ^ (2+η) by positivity)
    rw [← rpow_add hpH,show η + (2+η) = z by unfold η; ring]
    calc
      _ ≤ C * W t * T ^ z := hb
      _ ≤ C * (A * h t ^ (2 + η)) * T ^ z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp t) hc.le) (by positivity)
      _ = C*A * (T ^ z * h t ^ (2+η)) := by ring
      _ ≤ T * (T ^ z * h t ^ (2+η)) := mul_le_mul_of_nonneg_right hca (by positivity)
      _ = _ := by rw [rpow_add hpT,rpow_one]; ring
  apply (rpow_le_rpow_iff hpH.le (by positivity) hη).mp
  rw [← rpow_mul hpT.le,show D * η = z+1 by exact div_mul_cancel₀ _ hη.ne']
  exact hl

/-- For heights beyond the cutoff, the term with a negative exponent is
largest at the cutoff itself. -/
theorem high_main (ht : 1 ≤ T) (hz : 2 < z)
    (hH : T ^ (1+D) ≤ H) (hc : 0 < C) :
    H^2 / ((H / T)^z / C) ≤ C * T ^ (2-D*(z-2)) := by
  have hpT : 0 < T := by linarith
  have hpH := lt_of_lt_of_le (rpow_pos_of_pos hpT (1+D)) hH
  calc
    _ = C * T ^ z * H ^ ((2:ℝ) - z) := by
      rw [rpow_sub hpH,div_rpow hpH.le hpT.le,rpow_two]
      field_simp
    _ ≤ C * T ^ z * (T ^ (1+D)) ^ ((2:ℝ)-z) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos
        (by positivity) hH (by linarith)) (by positivity)
    _ = _ := by
      rw [mul_assoc,← rpow_mul hpT.le,← rpow_add hpT]
      congr 2
      ring

theorem threshold (ht : 1 ≤ T) (hz : 2 < z) (hc : 0 < C)
    (hH : T ^ (1+D) ≤ H) (hT : C ≤ T ^ (D*z)) :
    1 ≤ (H/T)^z / C := by
  have hpT : 0 < T := by linarith
  rw [one_le_div hc]
  refine hT.trans ?_
  rw [rpow_mul hpT.le]
  apply rpow_le_rpow (by positivity) _ (by linarith)
  rw [le_div_iff₀ hpT,← rpow_add_one hpT.ne',add_comm]
  exact hH

end BeyondBox.BranchFactors
