module

public import BeyondBox.Thin.Move

/-!
# Summing the two orientations of a prime transfer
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

theorem fibre (m : Mertens) (d : Depth U V n)
    (ha : exp ((n+2)*V) ≤ A) (hb : exp ((n+2)*V) ≤ B) (hd : 0 < Δ)
    (h : ∀ v ∈ s, In β A B Δ v) (hp : ∀ v ∈ s, present (segment U V) v.mul)
    (hi : ∀ v ∈ s, index U V v.mul = i) :
    (s.card:ℝ) ≤ cost * (24*A*B*Δ+6*((A+B)/exp U)) * ratio U i := by
  have hU : 0 < U := by linarith [d.lower]
  have hA := (exp_pos _).trans_le ha
  have hB := (exp_pos _).trans_le hb
  have hC := cost_pos
  let f := least (segment U V)
  let P := exp (U+i)
  have hh (v) (hv : v ∈ s) : U+i ≤ V ∧ P ≤ f v.mul ∧ (f v.mul:ℝ) ≤ 3*P ∧
      ¬ present (segment U (U+i)) v.mul := by
    unfold P f
    rw [← hi v hv]
    exact (position (hp v hv) hU.le).2
  rcases s.eq_empty_or_nonempty with hz|⟨w,hw⟩
  · rw [hz,card_empty,Nat.cast_zero]; unfold ratio; positivity
  have hr := (hh w hw).1
  let a (v : Point) := f v.mul ∣ v.x
  let l := s.filter a
  let t := s.filter fun v => ¬a v
  have hl : (l.card:ℝ) ≤ cost*ratio U i * (12*A*B*Δ+6*(A/P)) := by
    exact moved m d (le_add_of_nonneg_right (Nat.cast_nonneg i)) hr ha hB hd
      (fun v hv => h v (mem_filter.mp hv).1) f rfl
      (fun v hv => (hh v (mem_filter.mp hv).1).2.1)
      (fun v hv => (hh v (mem_filter.mp hv).1).2.2.1)
      (fun v hv => (mem_filter.mp hv).2)
      (fun v hv => (hh v (mem_filter.mp hv).1).2.2.2)
  have ht : (t.card:ℝ) ≤ cost*ratio U i * (12*B*A*Δ+6*(B/P)) := by
    rw [← card_image_of_injective t swap_injective]
    refine moved (β:=β) m d (le_add_of_nonneg_right (Nat.cast_nonneg i)) hr hb hA hd
      ?_ f rfl ?_ ?_ ?_ ?_
    all_goals
      intro v hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      obtain ⟨hy,hz⟩ := mem_filter.mp hy
    · exact (h y hy).swap
    · rw [swap_mul]; exact (hh y hy).2.1
    · rw [swap_mul]; exact (hh y hy).2.2.1
    · rw [swap_mul]
      have he := chosen (hp _ hy)
      exact ((mem_segment.mp he.1).1.dvd_mul.mp he.2).resolve_left hz
    rw [swap_mul]; exact (hh y hy).2.2.2
  rw [← card_filter_add_card_filter_not a,Nat.cast_add]
  refine (add_le_add hl ht).trans ?_
  have he : exp U ≤ P := exp_le_exp.mpr (by simp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ A+B) (exp_pos _) he)
        (by norm_num : (0:ℝ) ≤ 6))) hC.le) (by unfold ratio; positivity))
  exact le_of_eq (by ring)

end Thin

end BeyondBox.Pairs
