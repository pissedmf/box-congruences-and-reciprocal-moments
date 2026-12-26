module

public import BeyondBox.Thin.Shorten

/-!
# Summing the costs for one property at a given cutoff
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

variable {i' j' : ℕ}

def movedError (C K J ε F : ℝ) :=
  40*J*(9*C^3*F*(6*start ε J*J) + (exp J+1)*shortError K J)

variable {bad : ℕ → Prop}

variable (g : Setup C X J H ε K c u r M) (h : Sides C X J A B)
    (hC : C ≤ exp J) (hZ : Z ≤ stop ε J)
    (hf : 0 ≤ F) (hm : RareAfter A (start ε J) Z F bad)
include g h hC hf hm hZ

theorem Setup.summed (hl : ∀ x ∈ L, Exception M A B J (start ε J) Z bad x) :
    (L.card:ℝ) ≤ (X/H)*movedError C K J ε F := by
  have hx := g.xp
  have hh := g.hp
  have hk := g.kp
  have hj := g.jp
  have hc := g.cp'
  let U := start ε J
  let f (x : Pair) := index U Z x.1
  have hu : 1 ≤ U := by unfold U; linarith [g.lo]
  have hv := hu.trans g.upper
  have ht : ∀ x ∈ L, f x ∈ range ⌈stop ε J⌉₊ := by
    intro x hx
    have he := (position (hl x hx).2.2.1 (zero_le_one.trans hu)).1
    exact mem_range.mpr ((mem_range.mp he).trans_le (Nat.ceil_mono hZ))
  have he := sum_fiberwise_of_maps_to ht (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  have ha (i : ℕ) (_ : i ∈ range ⌈stop ε J⌉₊) :
      ((L.filter (fun x => f x = i)).card:ℝ) ≤
        40*J*((X/H)*(9*C^3*F*ratio U i + shortError K J)) := by
    rw [mul_assoc (9*C^3)]
    exact g.shorten h hC hf hm (fun x hx => hl x (mem_filter.mp hx).1)
      (fun x hx => (mem_filter.mp hx).2)
  have hg := sum_le_sum ha
  rw [he,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range] at hg
  have hn := Nat.ceil_lt_add_one (zero_le_one.trans hv)
  have hz : stop ε J ≤ exp J := (log_le_iff_le_exp (by linarith)).mp g.hi
  have hn' : (⌈stop ε J⌉₊:ℝ) ≤ exp J+1 := by linarith
  refine hg.trans ?_
  rw [movedError,mul_left_comm (X/H)]
  have hs : 0 ≤ shortError K J := by unfold shortError; positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (ratios hu hv g.big g.hi) (by positivity))
      (mul_le_mul_of_nonneg_right hn' hs)) (by positivity)) (by positivity)

end Thin

end BeyondBox.Pairs
