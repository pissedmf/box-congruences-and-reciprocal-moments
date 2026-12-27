module

public import BeyondBox.SiftTuples.LogFailure
public import BeyondBox.SiftTuples.Bands

/-!
# Primary failure mass for the concrete logarithmic bands
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open scoped Function

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

def indexedUnion (L : ρ → Finset ℕ) : Finset ℕ :=
  @Finset.biUnion ρ ℕ (fun a b => Classical.propDecidable (a = b)) univ L

theorem error_sum {T C R : ℝ} (ht : 0 < T) (hC : 0 < C) (hR : 0 ≤ R)
    (L : ι → ρ → Finset ℕ) (hs : ∀ i, ∀ j ∈ indexedUnion (L i), T ≤ (2:ℝ)^j) :
    (∑ i, (2 * ∑ j ∈ indexedUnion (L i), bandRate C R j)) ≤
      (Fintype.card ι:ℝ) * (4 * (3 * R / C) / T) := by
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_left (band_rates_sum ht hC hR _ (hs i))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

namespace ModelData

variable [Nonempty ι] {U : Finset ℕ} {P : ι → Finset ℕ}
  {a b : ι → ℕ} {w C q r : ℕ} {s : ℤ} {D : ModelData P U a b w C q r s}
  {H : ι → ℝ} {X A : ℝ}

/-- Relative to its fair-coin mass, the failure term has a decaying band
error of order the reciprocal of the least logarithmic band endpoint. -/
theorem Scale.primary (g : D.Scale H X A)
    (L : ι → ρ → Finset ℕ) (K : ℕ) (hd : ∀ i, Pairwise (Disjoint on L i))
    (hi : ∀ i, ∀ j ∈ indexedUnion (L i), band j ⊆ P i \ U)
    {T c R : ℝ} (ht : 0 < T) (hc : 0 < c) (hR : 0 ≤ R) (hr : R/T ≤ c/2)
    (hm : MertensInput c R T) (hs : ∀ i, ∀ j ∈ indexedUnion (L i), T ≤ (2:ℝ)^j)
    (he : (Fintype.card ι:ℝ) * (4 * (3 * R / c) / T) ≤ 1/2) :
    |(∑ x ∈ box a b with ∀ i r, ((L i r).filter fun j => ¬emptyBand band j (x i)).card < K,
        modelOnBox q s x) - volume a b * singularSeries q s (Fintype.card ι) * fairShare L K| ≤
      volume a b * singularSeries q s (Fintype.card ι) * fairShare L K *
        bandError L (fun _ => bandRate c R) +
      (12 * (Fintype.card ι:ℝ) + 6) * (∏ i, H i) * X ^ (-A) := by
  let B := fun i => restrictBands (P i \ U) band
  have h₁ (i : ι) (j : ℕ) (hj : j ∈ indexedUnion (L i)) :
      |2 * bandDensity (B i) j - 1| ≤ bandRate c R j := by
    unfold B
    rw [restrictBands_density (hi i j hj)]
    exact band_rate ht hc hR hr hm (hs i j hj)
  have h₂ := g.failure B L K (fun _ => bandRate c R)
    (fun _ => restrictBands_disjoint disjoint_bands)
    hd h₁ ((error_sum ht hc hR L hs).trans he)
  have h₃ : (box a b).filter (fails D.common C B L K) =
      (box a b).filter (fun x => ∀ i r, ((L i r).filter fun j => ¬emptyBand band j (x i)).card < K) := by
    refine filter_congr fun x hx => fails_iff D.common x ?_ D.cap band L K hi D.prime
    exact fun i => lt_of_le_of_lt (Nat.zero_le _)
      (mem_Ioc.mp (Fintype.mem_piFinset.mp hx i)).1
  rw [h₃] at h₂
  exact h₂

end ModelData

end BeyondBox.SiftTuples
