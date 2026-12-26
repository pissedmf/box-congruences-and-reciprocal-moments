module

public import BeyondBox.Drift.Sweep

/-!
# Two uniform bounds for a sweep through a nonintegral number of blocks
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

variable {s : ℝ}

theorem crude (J d : ℕ) (s t L : ℝ) :
    |sweep J d s t L - J*(L/d)| ≤ J := by
  have he := finite_error (segmentN J) (fun j => phi d (t-s*j) L - L/d)
      zero_le_one (by rw [segment_card] : ((segmentN J).card:ℝ) ≤ J)
      (fun _ _ => phi_error _ _ _)
  simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul,segment_card,mul_one,sweep] using he

theorem moving (hd : 0 < d) (hs : 0 < s) (hl : 0 < L) (t : ℝ) (hJ : 0 < J)
    (hu : s*J ≤ T) (hz : L ≤ s*J*z) :
    |sweep J d s t L - J*(L/d)| ≤ J*z+1+T := by
  let n := ⌊L/s⌋₊
  have hh : (n:ℝ) ≤ L/s := Nat.floor_le (by positivity)
  have hn := (le_div_iff₀ hs).mp hh
  have hp : L ≤ ((n:ℝ)+1)*s := ((div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)).le
  have h₀ := sweep_mono J d s t hn
  have h₁ := sweep_mono J d s t hp
  have h₂ := abs_le.mp (blocks J d s t n)
  have h₃ := abs_le.mp (blocks J d s t (n+1))
  rw [Nat.cast_succ] at h₃
  have hi : (n:ℝ) ≤ J*z :=
    hh.trans ((div_le_iff₀ hs).mpr (by linarith only [hz]))
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ht := (div_le_self (show 0 ≤ s*J by positivity) hd').trans hu
  have hw := mul_nonneg (Nat.cast_nonneg (α:=ℝ) J)
    (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) d))
  have hl' := mul_le_mul_of_nonneg_left hn hw
  have hr' := mul_le_mul_of_nonneg_left hp hw
  rw [abs_le]
  simp only [div_eq_mul_inv] at h₂ h₃ ht ⊢
  constructor <;> linarith only [h₀,h₁,h₂,h₃,hi,ht,hl',hr']

def step (J : ℕ) (T : ℝ) (i : ℕ) := T*(i/(J:ℝ))/J

theorem row_error (hd : 0 < d) (hh : Split T L z) (hJ : 0 < J) (t : ℝ)
    (hi : i ∈ segmentN J) :
    |sweep J d (step J T i) t L - J*(L/d)| ≤
      J*z+1+T+(if (i:ℝ) ≤ J*z then (J:ℝ) else 0) := by
  have hz := hh.pos
  have ht := hh.top
  split
  · exact (crude _ _ _ _ _).trans (le_add_of_nonneg_left (by positivity))
  rename_i he
  rw [add_zero]
  obtain ⟨hi,hj⟩ := mem_Icc.mp hi
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hp : (0:ℝ)<J := by exact_mod_cast hJ
  have hj' : (i:ℝ) ≤ J := by exact_mod_cast hj
  apply moving hd (by unfold step; positivity) hh.width t hJ
  · rw [step,div_mul_cancel₀ _ hp.ne']
    exact mul_le_of_le_one_right ht.le ((div_le_one hp).mpr hj')
  rw [step,div_mul_cancel₀ _ hp.ne']
  exact hh.slim hp hj' (lt_of_not_ge he)

end Drift

end BeyondBox.Pairs
