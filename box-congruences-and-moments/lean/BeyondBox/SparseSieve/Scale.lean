module

public import BeyondBox.SparseSieve.Drift

/-!
# Uniform size and approximation for every point in the square
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter

variable {α L ε : ℝ} {r b : ℚ} {v : Point}

theorem first_scale (hi : ExponentTwo α) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, First α L n →
      ∀ v ∈ grid (mag L 8.9),
        let Q := form (α.convergent n).den (α.convergent (n+1)).den v
        mag L 39.9 ≤ Q ∧ (Q:ℝ) ≤ mag L (39.9 + ε) := by
  let δ := min 1 (ε/2)
  have hd : 0 < δ := lt_min zero_lt_one (by positivity)
  have he' : 39.9+δ < 39.9+ε := by linarith [show δ ≤ ε/2 from min_le_right _ _]
  filter_upwards [first_basis hi,first_band hi hd (min_le_left _ _),
    mag_absorb 4 he',eventually_gt_atTop (0:ℝ)] with L hb hband hw hL
  intro n h v hv
  have hg := hb n h
  have hu := hband n h
  have hp := mag_pos L 8.9
  obtain ⟨⟨hl,hm⟩,⟨_,hn⟩⟩ := (mem_grid hp.le).mp hv
  dsimp only [form]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  constructor
  · have hc := mul_le_mul hl.le (hg.q₀ hL.le) (mag_pos _ _).le (by positivity)
    rw [mag_mul,show (8.9:ℝ)+31=39.9 by norm_num] at hc
    exact hc.trans (le_add_of_nonneg_right (by positivity))
  · have hn' : 0 ≤ 2*mag L 8.9 := by positivity
    refine le_trans (add_le_add (mul_le_mul hm (hg.grow.trans hu) (by positivity) hn')
      (mul_le_mul hn hu (by positivity) hn')) (le_trans ?_ hw)
    rw [mul_assoc,mag_mul,show (8.9:ℝ)+(31+δ)=39.9+δ by ring]
    exact le_of_eq (by ring)

end BeyondBox.SparseSieve
