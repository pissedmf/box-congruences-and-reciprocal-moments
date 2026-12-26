module

public import BeyondBox.Thin.Fibres

/-!
# Prime transfer with a harmonic cost independent of interval length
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

theorem occupied (m : Mertens) (d : Depth U V n)
    (ha : exp ((n+2)*V) ≤ A) (hb : exp ((n+2)*V) ≤ B) (hd : 0 < Δ)
    (h : ∀ v ∈ s, In β A B Δ v) (hp : ∀ v ∈ s, present (segment U V) v.mul)
    (hj : 1 ≤ J) (hv : log V ≤ J) :
    (s.card:ℝ) ≤ cost * (24*A*B*Δ+6*((A+B)/exp U)) * (6*U*J) := by
  have hU : 1 ≤ U := by linarith [d.lower]
  let f := fun v : Point => index U V v.mul
  have ht : ∀ v ∈ s, f v ∈ range ⌈V⌉₊ := fun v h => (position (hp v h) (zero_le_one.trans hU)).1
  have he := sum_fiberwise_of_maps_to (g := f) ht (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  have hA := (exp_pos _).trans_le ha
  have hB := (exp_pos _).trans_le hb
  have hC := cost_pos
  rw [← he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ratios hU (hU.trans d.upper) hj hv)
    (by positivity))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  refine fibre (β:=β) m d ha hb hd ?_ ?_ ?_
  · exact fun v hv => h v (mem_filter.mp hv).1
  · exact fun v hv => hp v (mem_filter.mp hv).1
  exact fun v hv => (mem_filter.mp hv).2

theorem absent (m : Mertens) (d : Depth U V n)
    (ha : exp ((n+2)*V) ≤ A) (hb : exp ((n+2)*V) ≤ B) (hd : 0 < Δ)
    (h : ∀ v ∈ s, In β A B Δ v) (hp : ∀ v ∈ s, ¬ present (segment U V) v.mul) :
    (s.card:ℝ) ≤ cost * (4*A*B*Δ + 6*(min A B)) * (U/V) := by
  have hA := (exp_pos _).trans_le ha
  have hB := (exp_pos _).trans_le hb
  have he : exp (((n:ℝ)+1)*V) ≤ exp ((n+2)*V) := exp_le_exp.mpr (by linarith [d.lower,d.upper])
  rcases le_total A B with h'|h'
  · rw [min_eq_left h']
    exact (sifted m d d.upper le_rfl (he.trans ha) hB hd h hp).trans_eq (by ring)
  rw [min_eq_right h',← card_image_of_injective s swap_injective]
  refine (sifted (β:=β) m d d.upper le_rfl (he.trans hb) hA hd ?_ ?_).trans_eq (by ring)
  all_goals
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  · exact (h _ hw).swap
  rw [swap_mul]; exact hp _ hw

theorem transfer (m : Mertens) (d : Depth U V n)
    (ha : exp ((n+2)*V) ≤ A) (hb : exp ((n+2)*V) ≤ B) (hd : 0 < Δ)
    (h : ∀ v ∈ s, In β A B Δ v) (hj : 1 ≤ J) (hv : log V ≤ J) :
    (s.card:ℝ) ≤ cost * (24*A*B*Δ+6*((A+B)/exp U)) * (6*U*J) +
      cost * (4*A*B*Δ+6*(min A B)) * (U/V) := by
  rw [← card_filter_add_card_filter_not (fun v => present (segment U V) v.mul),Nat.cast_add]
  exact add_le_add (occupied m d ha hb hd (fun v hv => h v (mem_filter.mp hv).1)
    (fun v hv => (mem_filter.mp hv).2) hj hv)
    (absent m d ha hb hd (fun v hv => h v (mem_filter.mp hv).1)
      (fun v hv => (mem_filter.mp hv).2))

end Thin

end BeyondBox.Pairs
