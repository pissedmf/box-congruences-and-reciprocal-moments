module

public import BeyondBox.Variance.Hits
public import BeyondBox.Arc.Reduce

/-!
# Translation averages on a complete rational grid
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {w v : ℕ} {p : ℝ}

theorem grid (hw : 0 < w) (v : ℕ) (u : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    |count ((v:ℝ)/w) u p w - w*p| ≤ 3*(w.gcd v : ℝ) := by
  let r := mkRat v w
  have hd : r.den * (w.gcd v) = w := by
    simp only [r,Rat.den_mkRat,ite_eq_right hw.ne',Int.natAbs_natCast]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hr : (r:ℝ) = v/(w:ℝ) := by
    simp only [r,Rat.mkRat_eq_divInt,Rat.cast_divInt_of_ne_zero _
      (by exact_mod_cast hw.ne' : (((w:ℤ):ℝ)) ≠ 0),Int.cast_natCast]
  have h := periods (exact_rotation r) h₀ h₁ u (w.gcd v)
  rwa [hr,← Nat.cast_mul,hd] at h

theorem translated (w v : ℕ) (u p x : ℝ) :
    ∑ j ∈ segmentN w, hit u p v (x+j/(w:ℝ)) = count ((v:ℝ)/w) (u-x*v) p w := by
  rw [Arc.count,hits,← sum_boole]
  refine sum_congr rfl fun j _ => ?_
  have he : inside (x+j/(w:ℝ)) u p v ↔ inside ((v:ℝ)/w) (u-x*v) p j := by
    apply exists_congr
    intro z
    simp only [Set.mem_Ico,div_eq_mul_inv]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  simp only [hit,he]

def joint (u p : ℝ) (w v : ℕ) (x : ℝ) := hit u p w x * hit u p v x

theorem good_joint (u p : ℝ) (w v : ℕ) : Good (joint u p w v) :=
  (good_hit u p w).mul (good_hit u p v)

theorem collapse (hw : 0 < w) (v : ℕ) (u p x : ℝ) :
    ∑ j ∈ segmentN w, joint u p w v (x+j/(w:ℝ)) =
      hit u p w x * count ((v:ℝ)/w) (u-x*v) p w := by
  rw [← translated,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [joint,hit_period u p w x _ j (by rw [div_mul_cancel₀ _ (by positivity),Int.cast_natCast])]

theorem total (w v : ℕ) (u p : ℝ) :
    avg (fun x => ∑ j ∈ segmentN w, joint u p w v (x+j/(w:ℝ))) =
      w * avg (joint u p w v) := by
  have hh : Function.Periodic (joint u p w v) 1 := (periodic u p w).mul (periodic u p v)
  rw [avg_sum (F := fun j : ℕ => fun x => joint u p w v (x+j/(w:ℝ)))
    (fun i _ => (good_joint u p w v).shift _)]
  simp only [avg_shift hh,sum_const,segment_card,nsmul_eq_mul]

end Variance

end BeyondBox.Pairs
