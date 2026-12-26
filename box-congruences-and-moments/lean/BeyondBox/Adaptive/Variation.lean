module

public import BeyondBox.Adaptive.Sieve

/-!
# Absolute summation of all retained translations in one class
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

open PrimeSum Buckets
open scoped ContDiff

open Divisor BeyondBox.Pairs.Fourier

variable {f : ℝ → ℂ}

namespace Slice

variable (l : Slice ε J)

theorem one_part (mt : Mertens) (hj : 1 ≤ J) (hC : 0 ≤ C) (hx : 0 ≤ X) (hp : 0 < H)
    (hm : Distributed C X H J ε M) (h : m ∈ (l.goodSet M).image l.part)
    (hc : HasCompactSupport f) (hd : Continuous f) (b x : ℝ) :
    ∑ w ∈ (l.goodSet M).filter (fun w => l.part w = m), ‖l.trace w (translate f b) x‖ ≤
      2 * sieveConstant C * (X/H) * exp (-9966*l.q) * (score (translate f b) m / m) := by
  refine (sum_le_card_nsmul _ _ (2*exp (32*l.q)*score (translate f b) m) ?_).trans ?_
  · intro w hw
    obtain ⟨hw',he⟩ := mem_filter.mp hw
    rw [← he]
    exact l.trace_le (mem_filter.mp hw').2 hc hd b x
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (l.sieved mt hj hC hx hp hm h)
    (mul_nonneg (by positivity) (score_nn b hc hd m))).trans_eq ?_
  rw [show -9966*l.q = -9998*l.q+32*l.q by ring,exp_add]
  ring

theorem variation (mt : Mertens) (b : ℝ) (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε J X H C M} (l : Slice ε J),
      1 ≤ J → 0 ≤ C → 0 ≤ X → 0 < H → Distributed C X H J ε M →
      ∀ x, ∑ w ∈ l.goodSet M, ‖l.trace w (translate f b) x‖ ≤
        K*sieveConstant C * (X/H) * exp (-46*base ε J) := by
  obtain ⟨K,hK,hs⟩ := smooth mt b hc hd
  refine ⟨2*K,by positivity,?_⟩
  intro ε J X H C M l hj hC hx hp hm x
  have hr : 0 ≤ sieveConstant C := by unfold sieveConstant; positivity
  have ht : ∀ m ∈ (l.goodSet M).image l.part, l.Ready m := by
    intro m h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hw).2.ready
  rw [← sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem l.part hw)]
  refine (sum_le_sum (fun m h => l.one_part mt hj hC hx hp hm h hc hd.continuous b x)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hs l _ ht) (by positivity)).trans ?_
  rw [show 2*sieveConstant C*(X/H)*exp (-9966*l.q)*(K*exp (9920*l.q)) =
    2*K*sieveConstant C*(X/H)*(exp (-9966*l.q)*exp (9920*l.q)) by ring,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [l.large])) (by positivity)

end Slice

end Thin

end BeyondBox.Pairs
