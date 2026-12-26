module

public import BeyondBox.Boundary.Second

/-!
# Stability of the boundary event in a cell of length one over N cubed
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

theorem near_transport (hN : 0 < N) (hu : |x-y| ≤ 1/(N:ℝ)^3) (u : ℝ) :
    near N u x ≤ near N (u+1) y := by
  unfold near edge totalHits
  refine sum_le_sum fun i hi => ?_
  have he : |(x-y)*(i:ℝ)^2| ≤ 1/N := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (i:ℝ))]
    refine le_trans (mul_le_mul hu (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (seg.mp hi).2 : (i:ℝ) ≤ N) 2) (sq_nonneg _) (by positivity)) ?_
    exact le_of_eq (by field_simp)
  rw [abs_le] at he
  unfold hit
  simp only [in_near]
  split
  next h =>
    obtain ⟨z,ha,hb⟩ := h
    rw [ite_eq_left (by rw [add_div]; exact ⟨z,by linarith,by linarith⟩)]
  split <;> norm_num

def boundaryEvent (N : ℕ) (u ε : ℝ) :=
  {x ∈ Set.Ico (0:ℝ) 1 | ε*N ≤ (near N u x)^2}

def boundaryFactor (u : ℝ) := 144*u + (2*u)^2

theorem boundary_prob (hu : 0 < u) (he : 0 < ε) (hn : 2*u ≤ N)
    (hN : 2 ≤ N) (hl : 1 ≤ log N) :
    law.real {y | ε*N ≤ (near N u y)^2} ≤ boundaryFactor u * log N / (ε*N) := by
  have ht : (0:ℝ) < N := by linarith
  refine (markov (near_good N u).sq (fun _ => sq_nonneg _) (mul_pos he ht)
    (fun _ hh => hh)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (edge_mean_square hu hn).trans ?_
  unfold boundaryFactor
  have hh := (H_mono (show N ≤ 2*N by omega)).trans (harmonic_log hN).2
  linarith [mul_le_mul_of_nonneg_left hh hu.le,mul_le_mul_of_nonneg_left hl (sq_nonneg (2*u))]

theorem boundary_fee (hN : 2 ≤ N) :
    fee (2/3) (1/(N:ℝ)^3) ≤ (1/(N:ℝ)^2) / (log N)^6 := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn := log_pos (by linarith : 1 < (N:ℝ))
  have hp : 0 < (N:ℝ) := by linarith
  have he : ((N:ℝ)^3)^(2/3:ℝ) = (N:ℝ)^2 := by
    rw [← rpow_natCast,← rpow_mul hp.le]
    norm_num
  rw [fee,one_div,inv_rpow (by positivity),he,log_inv,log_pow,neg_neg,← one_div]
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hn.le (by linarith) _)

end Spectrum

end BeyondBox.Pairs
