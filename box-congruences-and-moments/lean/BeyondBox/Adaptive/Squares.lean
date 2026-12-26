module

public import BeyondBox.Adaptive.Variation

/-!
# Products divisible by a square of a movable prime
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

def repeaters (W : Finset ℕ) := W.filter fun w => ¬l.clean w

theorem repeat_count (W : Finset ℕ) :
    ((l.repeaters W).card:ℝ) ≤ ∑ p ∈ l.movable, ((multiples W (p^2)).card:ℝ) := by
  have hs : l.repeaters W ⊆ (l.movable).biUnion (fun p => multiples W (p^2)) := by
    intro w hw
    obtain ⟨h,h'⟩ := mem_filter.mp hw
    unfold Slice.clean at h'
    push Not at h'
    obtain ⟨p,hp,hd⟩ := h'
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨h,hd⟩⟩
  rw [← Nat.cast_sum,Nat.cast_le]
  exact (card_le_card hs).trans card_biUnion_le

theorem medium_size : ((l.movable).card:ℝ) ≤ exp (cap ε J) := by
  have hs : l.movable ⊆ Icc 1 ⌊exp (cap ε J)⌋₊ := by
    intro p hp
    have hl := ((mem_segment.mp hp).1).pos
    have hu : (p:ℝ) ≤ exp (cap ε J) :=
      (log_le_iff_le_exp (by exact_mod_cast hl)).mp (l.end_lt hp)
    exact mem_Icc.mpr ⟨hl,Nat.le_floor hu⟩
  have ha := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ha
  exact (Nat.cast_le.mpr ha).trans (Nat.floor_le (by positivity))

theorem single (hj : 0 ≤ J) (he : 0 < ε) (he' : ε ≤ 1) {p : ℕ} (hp : p ∈ l.movable) :
    1 / ((p^2 : ℕ):ℝ) ≤ (p:ℝ)⁻¹ * exp (-(100*J)) := by
  have ht : 0 < (p:ℝ) := by exact_mod_cast ((mem_segment.mp hp).1).pos
  have h₀ : 100*J ≤ start ε J := by
    unfold start
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ he).mpr (by linarith)) hj
  have hh : 100*J ≤ log p :=
    h₀.trans ((l.lower.trans (exp_le_exp.mpr l.ordered)).trans (l.band_le hp))
  have he : (p:ℝ)⁻¹ ≤ exp (-(100*J)) := by
    rw [exp_neg]
    exact (inv_le_inv₀ ht (exp_pos _)).mpr ((le_log_iff_exp_le ht).mp hh)
  rw [Nat.cast_pow,sq,one_div,mul_inv]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem repeated (mt : Mertens) (hj : 1 ≤ J) (he : 0 < ε) (he' : ε ≤ 1)
    (hc : 0 ≤ C) (hx : 0 ≤ X) (hh : 0 < H) (hm : Distributed C X H J ε M) :
    ((l.repeaters M).card:ℝ) ≤ C*(X/H)*(20000*J+1)*exp (-(100*J)) := by
  obtain ⟨A,ha,ha',hd⟩ := hm
  have h₀ (p) (hp : p ∈ l.movable) :
      ((multiples M (p^2)).card:ℝ) ≤
        C * (X/H) * ((p:ℝ)⁻¹ * exp (-(100*J))) + C * (X/H)* exp (-depth ε J) := by
    have hi := (abs_le.mp (hd _ (pow_pos (mem_segment.mp hp).1.pos 2))).2
    refine le_trans (le_add_of_sub_left_le hi) ?_
    apply add_le_add _ le_rfl
    rw [div_eq_mul_one_div]
    exact mul_le_mul ha' (l.single (zero_le_one.trans hj) he he' hp) (by positivity) (ha.trans ha')
  refine (l.repeat_count M).trans ((sum_le_sum h₀).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  have hb : exp (cap ε J) * exp (-depth ε J) ≤ exp (-(100*J)) := by
    rw [← exp_add,exp_le_exp,Thin.depth]
    nlinarith [l.cap_one]
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (l.mass_limit mt) (exp_pos (-(100*J))).le)
    (show 0 ≤ C*(X/H) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    l.medium_size (exp_pos _).le).trans hb) (show 0 ≤ C*(X/H) by positivity)
  unfold mass at h₁
  linarith only [h₁,h₂]

end Slice

end Thin

end BeyondBox.Pairs
