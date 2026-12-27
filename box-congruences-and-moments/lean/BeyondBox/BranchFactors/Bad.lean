module

public import BeyondBox.BranchFactors.Geo

/-!
# A local integral at a fixed prime from the depth masses
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p θ C : ℝ}

/-- Comparison for arbitrary weighted contributions at depth k, allowing
negative local correction exponents at bad primes. -/
theorem depth_integrable {mass weight : ℕ → ℝ} (hp : 2 ≤ p) (hθ : θ < 1)
    (hm : ∀ k, mass k ≤ C * p ^ (-(k:ℝ)))
    (hw : ∀ k, weight k ≤ mass k * p ^ (θ * k))
    (hn : ∀ k, 0 ≤ weight k) :
    Summable weight ∧ (∑' k : ℕ, weight k) ≤ C * geomCost θ := by
  have hp' : 0 < p := by linarith
  have hgeo := (summable_geometric_of_lt_one (by positivity) (ratio_lt hθ)).mul_left C
  have hu : ∀ k : ℕ, weight k ≤ C * ((2:ℝ) ^ (θ-1)) ^ k := by
    intro k
    have hC : 0 ≤ C := by
      by_contra! hc
      have ht := mul_lt_mul_of_neg_left (rpow_pos_of_pos hp' (-(k:ℝ))) hc
      have hl : mass k < 0 := lt_of_le_of_lt (hm k) (by simpa using ht)
      exact (not_lt.mpr (hn k)) ((hw k).trans_lt
        (mul_neg_of_neg_of_pos hl (rpow_pos_of_pos hp' _)))
    calc
      _ ≤ C * p ^ (-(k:ℝ)) * p ^ (θ*k) := (hw k).trans
        (mul_le_mul_of_nonneg_right (hm k) (by positivity))
      _ = C * (p ^ (θ-1)) ^ k := by
        rw [mul_assoc,← rpow_add hp',← rpow_mul_natCast hp'.le]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (rpow_le_rpow_of_nonpos (by norm_num) hp (by linarith)) _) hC
  have hs := Summable.of_nonneg_of_le hn hu hgeo
  refine ⟨hs,(hs.tsum_le_tsum hu hgeo).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) (ratio_lt hθ)]
  rfl

/-- A positive total primitive mass gives a strictly positive local factor. -/
theorem depth_pos {mass weight : ℕ → ℝ}
    (hm : 0 < ∑' k, mass k) (he : ∀ k, 0 < mass k → 0 < weight k)
    (hn : ∀ k, 0 ≤ weight k) (hs : Summable weight) :
    0 < ∑' k, weight k := by
  have hex : ∃ k, 0 < mass k := by
    by_contra! h
    exact (not_le.mpr hm) (tsum_nonpos h)
  obtain ⟨k,hk⟩ := hex
  exact (he _ hk).trans_le (hs.le_tsum k (fun j _ => hn j))

end BeyondBox.BranchFactors
