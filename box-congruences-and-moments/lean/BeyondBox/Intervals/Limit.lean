module

public import BeyondBox.Intervals.Endpoints

/-!
# A scale law and its centered and ordered forms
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

def dilation (t : ℝ) (N : ℕ) := ((N:ℝ)^t)⁻¹

theorem dilates (ht : 0 < t) : Tendsto (dilation t) atTop (𝓝 0) :=
  ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

theorem dilates_pos (t : ℝ) (hn : 0 < N) : 0 < dilation t N := by unfold dilation; positivity

theorem dilates_room (ht : 0 < t) (a b : ℝ) : ∀ᶠ N in atTop, Room a b (dilation t N) := by
  have h := dilates ht
  have he (a : ℝ) : Tendsto (fun N => |a*dilation t N|) atTop (𝓝 0) := by
    simpa only [mul_zero,abs_zero] using (h.const_mul a).abs
  have hp : (0:ℝ) < 1/8 := by norm_num
  exact (h.eventually (ge_mem_nhds hp)).and
    (((he a).eventually (ge_mem_nhds hp)).and ((he b).eventually (ge_mem_nhds hp)))

def lawAt (x t : ℝ) := ∀ a b : ℝ, a < b → ∀ Q : ℕ → ℕ → Prop,
    (∀ N, Limit.ArcTest x (a*dilation t N) ((b-a)*dilation t N) (Q N)) →
    Tendsto (fun N => counted N (Q N) / (N:ℝ)^(2-t)) atTop (𝓝 ((b-a)/2))

theorem Uniform.law (h : Uniform x t) (ht : 0 < t) : lawAt x t := by
  intro a b hab Q hQ
  have ha : All x (fun N => (N:ℝ)^t) := h
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [ha.arcs hab he,dilates_room ht a b,eventually_gt_atTop 0] with N hh hr hn
  have hi := hh _ (dilates_pos t hn) (by rw [dilation,inv_inv]) hr (Q N) (hQ N)
  rw [Real.dist_eq,rpow_sub (by positivity),rpow_two,div_eq_mul_inv ((N:ℝ)^2)]
  exact hi

def centered (x t s : ℝ) (N : ℕ) :=
  counted N (fun w => ∃ z : ℤ, |x*w-z| ≤ s*dilation t N) / (N:ℝ)^(2-t)

def Centered (x t : ℝ) := ∀ s : ℝ, 0 < s → Tendsto (centered x t s) atTop (𝓝 s)

theorem lawAt.center (h : lawAt x t) : Centered x t := by
  intro s hs
  have he := h (-s) s (by linarith) (fun N w => ∃ z : ℤ, |x*w-z| ≤ s*dilation t N)
  rw [show (s - -s)/2=s by ring] at he
  refine he fun N => ?_
  convert Limit.on_closed x (-s*dilation t N) ((s- -s)*dilation t N) using 1
  ext w
  simp only [Limit.closed,Set.mem_Icc,abs_le,neg_mul,
    show -(s*dilation t N)+(s- -s)*dilation t N = s*dilation t N by ring]

theorem standard (h : Centered x 1) (hs : 0 < s) :
    Tendsto (Limit.statistic x s) atTop (𝓝 s) := by
  have he : Limit.statistic x s = centered x 1 s := by
    ext N
    unfold Limit.statistic Limit.near_zero centered counted dilation
    norm_num [div_eq_mul_inv]
  rw [he]
  exact h _ hs

end Spectrum

end BeyondBox.Pairs
