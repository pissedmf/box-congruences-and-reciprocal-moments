module

public import BeyondBox.UniformLittlewood.Forbidden
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# C10. From avoiding the binary bands back to the mixed minimum
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

open Real Filter

variable {S : Finset ℕ} {p j N : ℕ} {x : ℝ}

theorem stage_good (hp : p ∈ S)
    (hx : ∀ k ≥ N, x ∉ forbidden S p k) (hj : N ≤ 3^j) :
    tolerance (S.card-1) j ≤ U S (stageHeight j) x 0 := by
  have hQ : 0 < stageHeight j := by unfold stageHeight; positivity
  apply U_lower (by exact_mod_cast hQ)
  intro u hu huQ
  by_contra! h
  obtain ⟨m,i,a,hm,he,ha⟩ := center_of_bad (S := (↑S : Set ℕ)) (p := p) hp hu
    (by exact_mod_cast hQ) h
  have huQ' : u ≤ stageHeight j := by exact_mod_cast huQ
  have hmQ := (Nat.le_of_dvd hu (show m ∣ u by rw [he]; exact dvd_mul_left _ _)).trans huQ'
  let k := Nat.log 2 (stageHeight j * m)
  have hk0 : 3^j ≤ k := Nat.le_log_of_pow_le (by decide) (Nat.le_mul_of_pos_right _ hm)
  have hk1 : k ≤ 2*3^j := by
    have hh := Nat.log_mono_right (b := 2) (Nat.mul_le_mul_left (stageHeight j) hmQ)
    rw [stageHeight, ← pow_add,Nat.log_pow (by decide), ← two_mul] at hh
    exact hh
  have hlo : 2^k ≤ stageHeight j * m := Nat.pow_log_le_self _ (by positivity)
  have hhi : stageHeight j * m < 2*2^k := by
    rw [mul_comm (2:ℕ),← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  exact hx k (hj.trans hk0) ⟨j,u,m,i,a,⟨hk0,hk1⟩,hu,huQ',hm,he,hlo,hhi,ha⟩

theorem stage_logs (hj : 5 ≤ j) :
    (3:ℝ)^j+1 ≤ 4*log (stageHeight j) ∧ (j:ℝ)+1 ≤ 4*log (log (stageHeight j)) := by
  have he : log (stageHeight j) = (3:ℝ)^j * log 2 := by
    rw [stageHeight,Nat.cast_pow,log_pow]
    push_cast
    rfl
  have h₂ : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h₃ : 1/2 ≤ log 3 := h₂.trans (log_le_log (by norm_num) (by norm_num))
  have hlog : -1 ≤ log (log 2) := by
    refine le_trans ?_ (log_le_log (by norm_num : (0:ℝ) < 1/2) h₂)
    rw [log_div (by norm_num) (by norm_num),log_one]
    linarith [log_two_lt_d9]
  rw [he,log_mul (by positivity) (by linarith),log_pow]
  constructor
  · nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := j)]
  · have hj' : 5 ≤ (j:ℝ) := by exact_mod_cast hj
    nlinarith

def slowConstant (d : ℕ) : ℝ := 1 / (4096 * (4:ℝ)^d * (64*((d:ℝ)+4)))

theorem slowConstant_pos (d : ℕ) : 0 < slowConstant d := by unfold slowConstant; positivity

theorem stage_tolerance (d : ℕ) (hj : 5 ≤ j) :
    slowConstant d / (log (stageHeight j)^d * log (log (stageHeight j))) ≤
    tolerance d j := by
  obtain ⟨h₁,h₂⟩ := stage_logs hj
  have h₃ : (classes d j : ℝ) ≤ (4*log (stageHeight j))^d := by
    unfold classes
    push_cast
    exact pow_le_pow_left₀ (by positivity) h₁ _
  unfold slowConstant tolerance
  rw [← div_mul_eq_div_div]
  apply one_div_le_one_div_of_le (by unfold classes; positivity)
  calc
    _ ≤ 4096 * (4*log (stageHeight j))^d *
        (16*((d:ℝ)+4)*(4*log (log (stageHeight j)))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by norm_num))
        (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity)
        (mul_nonneg (by norm_num) ((by positivity : (0:ℝ) ≤ classes d j).trans h₃))
    _ = _ := by rw [mul_pow]; ring

/-- Eventual avoidance at binary scales suffices for the claimed logarithmic bound. -/
theorem stage_eventually (hp : p ∈ S) (hx : ∀ k ≥ N, x ∉ forbidden S p k) :
    ∀ᶠ j : ℕ in atTop,
      slowConstant (S.card-1) / (log (stageHeight j)^(S.card-1) * log (log (stageHeight j)))
      ≤ U S (stageHeight j) x 0 := by
  filter_upwards [eventually_ge_atTop 5,eventually_ge_atTop N] with j hj hN
  exact (stage_tolerance _ hj).trans
    (stage_good hp hx (hN.trans (Nat.lt_pow_self (by decide : 1 < 3)).le))

end BeyondBox.UniformLittlewood
