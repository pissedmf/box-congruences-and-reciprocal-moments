module

public import BeyondBox.SphereCaps.Form
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt

/-!
# Uniform comparison with the coordinate maximum
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.SphereCaps

namespace Form

theorem q_continuous (Q : Form) : Continuous (fun x : Vec ℝ => Q.q x) := by
  unfold q
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)

/-- A fixed comparison constant works simultaneously for every radius. -/
theorem metric (Q : Form) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : Vec ℝ, ∀ R : ℝ, 0 < R → Q.q x = R ^ 2 →
      (∀ i, |x i| ≤ M * R) ∧ (∀ L : ℝ, (∀ i, |x i| ≤ L) → R ≤ M * L) := by
  let S := Metric.sphere (0 : Vec ℝ) 1
  have hc : IsCompact S := isCompact_sphere _ _
  have he : S.Nonempty := by
    refine ⟨1,?_⟩
    simp [S]
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn he Q.q_continuous.continuousOn
  obtain ⟨b,hb,hmax⟩ := hc.exists_isMaxOn he Q.q_continuous.continuousOn
  have hn (x : Vec ℝ) (hx : x ∈ S) : x ≠ 0 := by
    rintro rfl
    simp [S] at hx
  have hqa := Q.q_pos (hn a ha)
  have hqb := Q.q_pos (hn b hb)
  refine ⟨max 1 (max (√(Q.q a))⁻¹ (√(Q.q b))),le_max_left _ _,?_⟩
  intro x R hR hx
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp only [q_zero] at hx
    nlinarith
  have hnx := norm_pos_iff.mpr hx₀
  let y := (‖x‖)⁻¹ • x
  have hy : y ∈ S := by simp [S,y,norm_smul,hnx.ne']
  have heq : Q.q y = (R / ‖x‖) ^ 2 := by
    change Q.q (fun i => ‖x‖⁻¹ * x i) = _
    rw [q_scale,hx,div_eq_mul_inv,mul_pow,mul_comm]
  have hs : √(Q.q y) = R / ‖x‖ := by rw [heq,sqrt_sq (by positivity)]
  have hlo := sqrt_le_sqrt (hmin hy)
  have hhi := sqrt_le_sqrt (hmax hy)
  rw [hs] at hlo hhi
  constructor
  · intro i
    have h₁ : ‖x‖ ≤ (√(Q.q a))⁻¹ * R :=
      (le_inv_mul_iff₀ (by positivity)).mpr ((le_div_iff₀ hnx).mp hlo)
    have h₂ : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
    exact h₂.trans (h₁.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hR.le))
  intro L hL
  have hl : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hxL : ‖x‖ ≤ L := (pi_norm_le_iff_of_nonneg hl).mpr hL
  exact ((div_le_iff₀ hnx).mp hhi).trans
    (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) hxL hnx.le
      (zero_le_one.trans (le_max_left _ _)))

end Form

end BeyondBox.SphereCaps
