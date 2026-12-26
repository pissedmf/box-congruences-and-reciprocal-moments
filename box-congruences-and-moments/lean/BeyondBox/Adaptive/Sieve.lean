module

public import BeyondBox.Adaptive.Distribution

/-!
# Counting products with a prescribed movable part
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

namespace Slice

variable (l : Slice ε J)

def goodSet (M : Finset ℕ) := M.filter l.Good

theorem end_lt (hp : p ∈ l.movable) : log p ≤ cap ε J :=
  (l.high (mem_union_right _ hp)).2.le.trans (exp_le_exp.mpr (by linarith [l.large]))

include l in
theorem cap_one : 1 ≤ cap ε J := by unfold cap; exact one_le_exp (by linarith [l.positive,l.span,l.qp,l.large])

theorem mass_limit (mt : Mertens) : mass l.movable ≤ 20000*J := by
  linarith [(abs_le.mp (l.mass_move mt)).2,l.positive,l.span,l.big]

theorem cost_sieve (hj : 1 ≤ J) (hw : l.Good w) :
    exp (order J * cap ε J) * exp (-depth ε J) ≤
      1/(l.part w:ℝ)*exp (-9998*l.q) := by
  have hp : 0 < (l.part w:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (l.simple _).ne_zero
  have hl := l.size hw.pos hw.bound
  have hh := hl.trans (mul_le_mul_of_nonneg_left (show exp (J-l.q) ≤ cap ε J from
    exp_le_exp.mpr (by linarith [l.large])) (by linarith))
  have ht := l.cap_one
  have hi := mul_le_mul_of_nonneg_right (Size.volume (zero_le_one.trans hj)) (zero_le_one.trans ht)
  rw [← exp_add,one_div,← exp_log hp,← exp_neg,← exp_add,exp_le_exp]
  unfold Thin.depth
  linarith [mul_le_mul_of_nonneg_left ht (zero_le_one.trans hj),l.positive,l.span,l.qp]

theorem sieved (mt : Mertens) (hj : 1 ≤ J) (hc : 0 ≤ C) (hx : 0 ≤ X) (hp : 0 < H)
    (hm : Distributed C X H J ε M) (h : m ∈ (l.goodSet M).image l.part) :
    (((l.goodSet M).filter fun w => l.part w = m).card:ℝ) ≤
      sieveConstant C * (X/H) / m * exp (-9998*l.q) := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  have ht : (l.goodSet M).filter (fun u => l.part u = l.part w) ⊆
      avoid M l.movable (l.part w) := by
    intro u hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    obtain ⟨hW,hu'⟩ := mem_filter.mp hu
    rw [← he]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hW,l.whole _⟩,hu'.clean.avoids hu'.pos.ne'⟩
  obtain ⟨A,ha,ha',hd⟩ := hm
  have hs := upper_sieve hd ha (by positivity) (Nat.pos_of_ne_zero (l.simple w).ne_zero)
    (S:=l.movable) (fun p hp => (mem_segment.mp hp).1) (even_order J)
    (deep hj (l.mass_limit mt)) (zero_le_one.trans l.cap_one) (fun _ hp => l.end_lt hp)
  have h₁ : A / (l.part w:ℝ) * (2 * exp (-mass l.movable)) ≤
      C * (X/H) / l.part w * (2 * exp (2 + -9998*l.q)) := by
    apply mul_le_mul (div_le_div_of_nonneg_right ha' (by positivity)) _ (by positivity)
      (div_nonneg (ha.trans ha') (by positivity))
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith [(abs_le.mp (l.mass_move mt)).1])) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left (l.cost_sieve hj (mem_filter.mp hw).2)
    (show 0 ≤ C*(X/H) by positivity)
  rw [mul_left_comm (C*(X/H))] at h₂
  refine (Nat.cast_le.mpr (card_le_card ht)).trans (hs.trans ((add_le_add h₁ h₂).trans_eq ?_))
  unfold sieveConstant
  rw [exp_add]
  ring

end Slice

end Thin

end BeyondBox.Pairs
