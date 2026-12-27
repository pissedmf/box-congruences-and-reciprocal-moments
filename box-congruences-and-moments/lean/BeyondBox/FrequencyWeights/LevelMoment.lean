module

public import BeyondBox.FrequencyWeights.Scale

/-!
# Squared frequency moments of equal-length increments on nested lists
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FrequencyWeights

open Filter Pairs.Size Pairs.Variance

variable {ι : Type*} [DecidableEq ι] {s : ℕ → Finset ι} {ξ : ι → ℝ}

/-- Aggregate second moment at a fixed block length. The threshold for N
is uniform over all factorizations and all frequency prefixes. -/
def LevelMoment (s : ℕ → Finset ι) (ξ : ι → ℝ) (μ : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/μ → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ m ∈ segmentN (N^6),
      ∀ K L : ℕ, K*L=N →
        ∑ h ∈ segmentN m, ∑ k ∈ range K,
          ‖∑ i ∈ s ((k+1)*L) \ s (k*L), (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖^2 ≤
        C*(N:ℝ)^ε*((N:ℝ)^2*m + (N:ℝ)^(4-4*θ)*(m:ℝ)^(2-2*θ))

/-- The level size telescopes, including when the initial list is nonempty. -/
theorem level_card_le (hs : Monotone s) (K L : ℕ) :
    ∑ k ∈ range K, ((s ((k+1)*L) \ s (k*L)).card:ℝ) ≤ ((s (K*L)).card:ℝ) := by
  have he (k : ℕ) : ((s ((k+1)*L) \ s (k*L)).card:ℝ) =
      ((s ((k+1)*L)).card:ℝ) - ((s (k*L)).card:ℝ) := by
    have hi := hs (Nat.mul_le_mul_right L (Nat.le_succ k))
    rw [card_sdiff_of_subset hi, Nat.cast_sub (card_le_card hi)]
  simp_rw [he]
  rw [sum_range_sub (fun k => ((s (k*L)).card:ℝ))]
  exact sub_le_self _ (by positivity)

variable {N K L : ℕ} {p A D θ ε : ℝ}

/-- The cutoff N^2 suffices at all widths at least N^(-2), so we only
invoke the moment bound on a subrange of the allowed frequencies. -/
theorem level_avg_le (hs : Monotone s) (hN : 0 < N) (hKL : K*L=N)
    (hp : 1/(N:ℝ)^2 ≤ p) (hp' : p ≤ 1) (u : ℝ)
    (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hsize : ((s N).card:ℝ) ≤ A*(N:ℝ)^2)
    (hb : ∀ m ∈ segmentN (N^6), ∑ h ∈ segmentN m, ∑ k ∈ range K,
        ‖∑ i ∈ s ((k+1)*L) \ s (k*L), (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖^2 ≤
      D*((N:ℝ)^2*m + (N:ℝ)^(4-4*θ)*(m:ℝ)^(2-2*θ))) :
    ∑ k ∈ range K, avg (fun y =>
      (SelbergArc.count (s ((k+1)*L) \ s (k*L)) ξ y u p -
        ((s ((k+1)*L) \ s (k*L)).card:ℝ)*p)^2) ≤
      16 * (A^2 + (1 + 2*H (N^2))*D) * ((N:ℝ)^2*p + (N:ℝ)^(4-4*θ)*p^(2*θ)) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  refine block_avg_of_scale (range K) (fun k => s ((k+1)*L) \ s (k*L)) ξ u
    (pow_pos hN 2) (by simpa only [Nat.cast_pow] using hp) hp' hn
    (by simp only [Nat.cast_pow, le_refl]) hD hθ hθ' ?_ ?_
  · exact (level_card_le hs K L).trans (by rwa [hKL])
  intro m hm
  have hm' : m ∈ segmentN (N^6) :=
    seg.mpr ⟨(seg.mp hm).1, (seg.mp hm).2.trans
      (Nat.pow_le_pow_right hN (by decide : 2 ≤ 6))⟩
  refine (hb m hm').trans_eq ?_
  rw [show 4-4*θ = 2+(2-4*θ) by ring, Real.rpow_add hn, Real.rpow_two]
  ring

/-- Spend half the exponent on the aggregate estimate and half on its
harmonic factor, with the constant uniform in the length of a block. -/
theorem level_cost_le (hN : 0 < N) (he : 0 < ε) (hD : 0 < D) (A : ℝ)
    (hH : 1 + H (N^2) ≤ 7*(N:ℝ)^(ε/2)) :
    16 * (A^2 + (1 + 2*H (N^2))*(D*(N:ℝ)^(ε/2))) ≤
      16 * (A^2 + 14*D) * (N:ℝ)^ε := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
  have hl : 1 + 2*H (N^2) ≤ 14*(N:ℝ)^(ε/2) := by linarith
  have hsub : (N:ℝ)^ε = (N:ℝ)^(ε/2)*(N:ℝ)^(ε/2) := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc
    _ ≤ 16 * (A^2 * (N:ℝ)^ε + 14*(N:ℝ)^(ε/2)*(D*(N:ℝ)^(ε/2))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hn he.le))
        (mul_le_mul_of_nonneg_right hl (by positivity))) (by norm_num)
    _ = _ := by rw [hsub]; ring

end BeyondBox.FrequencyWeights
