module

public import BeyondBox.Pairs.Products

/-!
# The retained part of the dilation difference gains a power of the logarithm
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open BeyondBox.Pairs.Fourier

namespace Divisor

open PrimeBins ArithmeticFunction
open scoped ContDiff

variable {F : ℝ → ℂ} {q : ℝ} {w m : ℕ}

open Filter

/-- Sum over products first. The translations from different divisors need no common maximizer. -/
theorem retained (h : Mertens) (b : ℝ) (hc : HasCompactSupport F) (hd : ContDiff ℝ ∞ F) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q : ℝ in atTop,
      ∀ {s : Finset ℕ} {a : ℕ → ℕ} {G : ℕ → ℂ} {A J : ℝ},
      (∀ w ∈ s, Good q w (a w)) → (∀ w ∈ s, ‖G w‖ ≤ J) → 0 ≤ J → 0 ≤ A →
      (∀ m ∈ s.image a, ((s.filter fun w => a w = m).card:ℝ) ≤ A / m * exp (-9998*q)) →
      ∀ x : ℝ, ∑ w ∈ s, ‖G w * value (translate F b) w x‖ ≤ A * J * K * exp (-72*q) := by
  obtain ⟨K,hK,hk⟩ := divisor_smoothing h b hc hd
  refine ⟨K,hK,?_⟩
  filter_upwards [hk] with q hq
  intro s a G A J hs hg hj ha hu x
  have hf : ∀ m ∈ s.image a, fits q m := by
    intro m hm
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hm
    exact (hs w hw).fits
  have he : ∀ w ∈ s, a w ∈ s.image a := fun _ hw => mem_image_of_mem _ hw
  rw [← sum_fiberwise_of_maps_to he]
  refine le_trans (b := ∑ m ∈ s.image a,
    A * J * exp (-9992*q) * (score (translate F b) m / m)) (sum_le_sum ?_) ?_
  · intro m hm
    apply fiber b hc hd.continuous _ (fun w hw => hg w (mem_filter.mp hw).1) hj (hu m hm)
    intro w hw
    obtain ⟨hw,heq⟩ := mem_filter.mp hw
    rw [← heq]
    exact hs _ hw
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hq _ hf) (by positivity :
    0 ≤ A * J * exp (-9992*q))).trans_eq ?_
  rw [show -72*q = -9992*q + 9920*q by ring,exp_add]
  ring

end Divisor

end BeyondBox.Pairs
