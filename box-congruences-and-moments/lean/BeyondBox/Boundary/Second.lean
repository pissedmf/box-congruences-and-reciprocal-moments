module

public import BeyondBox.Gauge.Transfer

/-!
# A quadratic mean for the number of observations near the endpoints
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

/-- A coefficient within distance u/N of the cut, with one endpoint included. -/
def near (N : ℕ) (u x : ℝ) := edge N (-(u/N)) (2*u/N) x

theorem near_nn (N : ℕ) (u x : ℝ) : 0 ≤ near N u x :=
  sum_nonneg (s:=segmentN N) fun i _ => hit_nn (-(u/N)) (2*u/N) (i^2) x

theorem in_near : Arc.inside x (-(u/N)) (2*u/N) (i^2) ↔
    ∃ z : ℤ, -(u/N) ≤ x*(i:ℝ)^2-z ∧ x*(i:ℝ)^2-z < u/N := by
  simp only [inside,Nat.cast_pow,Set.mem_Ico,show -(u/N)+2*u/N=u/N by ring]

theorem near_mono (hm : M ≤ N) (hu : u/M ≤ p/N) (x : ℝ) :
    near M u x ≤ near N p x := by
  have hs : segmentN M ⊆ segmentN N := Icc_subset_Icc le_rfl hm
  unfold near edge totalHits
  let g (i : ℕ) := hit (-(p/N)) (2*p/N) (i^2) x
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f:=g) (fun _ _ _ => hit_nn ..))
  refine sum_le_sum fun i _ => ?_
  unfold g hit
  simp only [in_near]
  split
  next h =>
    obtain ⟨z,ha,hb⟩ := h
    rw [ite_eq_left (by exact ⟨z,by linarith,by linarith⟩)]
  split <;> norm_num

theorem near_good (N : ℕ) (u : ℝ) : Good (near N u) :=
  total_good (segmentN N) (fun i => i^2) _ _

theorem edge_mean_square (hu : 0 < u) (hn : 2*u ≤ N) :
    avg (fun x => (near N u x)^2) ≤ 24*u*H N+(2*u)^2 := by
  have hp : 0 < (N:ℝ) := by linarith
  have h₁ : 2*u/N ≤ 1 := (div_le_one hp).mpr hn
  have h₀ : 0 ≤ 2*u/N := by positivity
  have he := edge_variance h₀ h₁ (-(u/N)) N
  have ha : avg (near N u) = N * (2*u/N) := by
    have h := total_avg (s:=segmentN N) (f:=fun i => i^2)
      (fun i hi => pow_pos (seg.mp hi).1 _) h₀ h₁ (-(u/N))
    rw [segment_card] at h
    exact h
  change moment (near N u) _ ≤ _ at he
  rw [identity (near_good ..),ha,sub_self,mul_zero,add_zero,
    mul_div_cancel₀ _ hp.ne',mul_assoc 12,div_mul_cancel₀ _ hp.ne'] at he
  linarith

end Spectrum

end BeyondBox.Pairs
