module

public import BeyondBox.Drift.Blocks

/-!
# Uniform grid average for a single divisor
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Arc Endpoint Hyperbola
open Size hiding row
open scoped Topology

namespace Drift

variable {a h k : ℤ} {q d i j m n u v J : ℕ}
  {A B C L T X Y Z t z x y : ℝ}

def total (J d : ℕ) (T t L : ℝ) :=
  ∑ p ∈ mesh J, phi d (t-height T J J p.1 p.2) L

theorem total_error (hd : 0 < d) (hh : Split T L z) (hJ : 0 < J) (t : ℝ) :
    |total J d T t L - (J:ℝ)^2*(L/d)| ≤
      (J:ℝ)^2*(2*z+(1+T)/J) := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have he : total J d T t L = ∑ i ∈ segmentN J, sweep J d (step J T i) t L := by
    rw [total,mesh,sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show height T J J i j = step J T i * j by unfold height step; ring]
  have hu := sum_le_sum (fun i (hi : i ∈ segmentN J) => row_error hd hh hJ t hi)
  have hi := le_trans (abs_sum_le_sum_abs _ _) hu
  rw [sum_sub_distrib,sum_const,segment_card,nsmul_eq_mul,← he,
    sum_add_distrib,sum_const,segment_card,nsmul_eq_mul,← sum_filter,
    sum_const,nsmul_eq_mul] at hi
  have hs := mul_le_mul_of_nonneg_right (short_rows J hh.pos.le) hJ'.le
  rw [show (J:ℝ)^2*(2*z+(1+T)/J) = J*(J*z+1+T)+(J*z)*J by field_simp; ring,
    sq,mul_assoc]
  exact hi.trans (by linarith only [hs])

theorem height_bounds (ht : 0 ≤ T) {p : ℕ × ℕ} (hp : p ∈ mesh J) :
    0 ≤ height T J J p.1 p.2 ∧ height T J J p.1 p.2 ≤ T := by
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hJ : 0 < J := hl.trans hu
  have hi' : (p.1:ℝ)/J ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hu)
  have hj' : (p.2:ℝ)/J ≤ 1 := (div_le_one (by positivity)).mpr
    (by exact_mod_cast (mem_Icc.mp hj).2)
  unfold height
  exact ⟨by positivity,(mul_le_of_le_one_right (by positivity) hj').trans
    (mul_le_of_le_one_right ht hi')⟩

theorem label_of_lit (ht : 0 ≤ T) {p : ℕ × ℕ} (hp : p ∈ mesh J)
    (hw : lit J T t L h p) : h ∈ labels t T L := by
  rw [labels,mem_integers]
  obtain ⟨hl,hu⟩ := height_bounds ht hp
  obtain ⟨hv,hw⟩ := hw
  exact ⟨by linarith,by linarith⟩

end Drift

end BeyondBox.Pairs
