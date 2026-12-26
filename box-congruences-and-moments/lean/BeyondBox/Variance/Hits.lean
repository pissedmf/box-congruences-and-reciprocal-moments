module

public import BeyondBox.Variance.Mean

/-!
# Uniformity of one integer frequency
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {u p : ℝ} {w : ℕ}

def hit (u p : ℝ) (w : ℕ) (x : ℝ) : ℝ := if inside x u p w then 1 else 0

theorem good_hit (u p : ℝ) (w : ℕ) : Good (hit u p w) := by
  refine ⟨Measurable.ite ?_ measurable_const measurable_const,1,fun x => ?_⟩
  · unfold inside
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun z => (measurableSet_Ico.preimage
      ((measurable_id.mul_const (w : ℝ)).sub_const (z : ℝ)))
  unfold hit
  split <;> simp

theorem hit_period (u p : ℝ) (w : ℕ) (x d : ℝ) (z : ℤ) (h : d*w = z) :
    hit u p w (x+d) = hit u p w x := by
  suffices inside (x+d) u p w ↔ inside x u p w by simp only [hit,this]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a-z,by rw [Int.cast_sub,show x*w-((a:ℝ)-z)=(x+d)*w-a by linarith]; exact ha⟩
  rintro ⟨a,ha⟩
  exact ⟨a+z,by rw [Int.cast_add,show (x+d)*w-((a:ℝ)+z)=x*w-a by linarith]; exact ha⟩

theorem periodic (u p : ℝ) (w : ℕ) : Function.Periodic (hit u p w) 1 :=
  fun x => hit_period u p w x 1 w (by simp)

theorem avg_one (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (u : ℝ) : avg (hit u p 1) = p := by
  have he : (∫ x in (0:ℝ)..1, hit u p 1 x) = ∫ x in u..u+1, hit u p 1 x := by
    simpa using (periodic u p 1).intervalIntegral_add_eq 0 u
  rw [avg_interval,he,intervalIntegral.integral_of_le (by linarith),← integral_Ico_eq_integral_Ioc]
  have he' : Set.EqOn (hit u p 1) ((Set.Ico u (u+p)).indicator fun _ => (1:ℝ))
      (Set.Ico u (u+1)) := by
    intro x hx
    have h : inside x u p 1 ↔ x ∈ Set.Ico u (u+p) := by
      simp only [inside,Nat.cast_one,mul_one,Set.mem_Ico] at *
      constructor
      · rintro ⟨z,hz⟩
        have hza : (-1:ℤ) < z := by exact_mod_cast (show (-1:ℝ) < z by linarith)
        have hzb : z < (1:ℤ) := by exact_mod_cast (show (z:ℝ) < 1 by linarith)
        have : z = 0 := by omega
        simpa [this] using hz
      intro hy
      exact ⟨0,by simpa using hy⟩
    simp only [hit,h,Set.indicator]
  rw [setIntegral_congr_fun measurableSet_Ico he',setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_self_of_subset_right (Set.Ico_subset_Ico_right (by linarith)),
    setIntegral_const,volume_real_Ico,add_sub_cancel_left,max_eq_left h₀,smul_eq_mul,mul_one]

theorem avg_hit (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hw : 0 < w) (u : ℝ) : avg (hit u p w) = p := by
  have h : hit u p w = fun x => hit u p 1 (x*w) := by
    ext x
    simp [hit,inside]
  have he := (periodic u p 1).intervalIntegral_add_zsmul_eq w 0 (good_hit u p 1).interval
  have ho := avg_one h₀ h₁ u
  rw [avg_interval] at ho
  simp only [zsmul_eq_mul,Int.cast_natCast,mul_one,zero_add,ho] at he
  rw [h,avg_interval,intervalIntegral.integral_comp_mul_right _ (by positivity),zero_mul,one_mul,
    he,smul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

end Variance

end BeyondBox.Pairs
