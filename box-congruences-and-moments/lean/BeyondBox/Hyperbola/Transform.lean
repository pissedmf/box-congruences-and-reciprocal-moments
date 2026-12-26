module

public import BeyondBox.Hyperbola.Rectangles

/-!
# Exact reduction of the count on each box
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Endpoint
open scoped Topology

namespace Hyperbola

variable {a h : ℤ} {q d j b u v m n : ℕ} {x X y Y U V Z C : ℝ}

def count (a h : ℤ) (q : ℕ) (x X y Y : ℝ) : ℝ := (box a h q x X y Y).card

theorem injective (hm : 0 < m) (hn : 0 < n) : Function.Injective (scale m n) := by
  rintro ⟨u,v⟩ ⟨i,k⟩ he
  exact Prod.ext (Nat.mul_left_cancel hm (congrArg Prod.fst he))
    (Nat.mul_left_cancel hn (congrArg Prod.snd he))

theorem transform (hd : d = common h q) (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (hx : 0 ≤ x) (hX : 0 ≤ X) (hy : 0 ≤ y) (hY : 0 ≤ Y) :
    count a h q x X y Y =
      ∑ j ∈ d.divisors, ∑ b ∈ (d/j).divisors, mu b *
        count (a*b) (h/d) (q/d) (x/(j*b:ℕ)) (X/(j*b:ℕ)) (y/(d/j:ℕ)) (Y/(d/j:ℕ)) := by
  have hp : 0 < d := by rw [hd]; exact common_pos h hq
  let S := box a h q x X y Y
  calc
    _ = ∑ _ ∈ S, (1:ℝ) := by simp [count,S]
    _ = ∑ p ∈ S, ∑ j ∈ d.divisors, ∑ b ∈ (d/j).divisors,
         if inPart d j b p then mu b else 0 := by
        refine sum_congr rfl ?_
        rintro ⟨u,v⟩ hw
        exact (partition hp (hd.symm ▸ divides ha (mem_filter.mp hw).2)).symm
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b hb => ?_
        have hm := mul_pos (Nat.pos_of_mem_divisors hj) (Nat.pos_of_mem_divisors hb)
        have hn := quotient_pos hp (Nat.dvd_of_mem_divisors hj)
        unfold S
        rw [← sum_filter,scale_part hd hq hj hb hx hX hy hY,sum_const,nsmul_eq_mul,
          card_image_of_injective _ (injective hm hn),mul_comm]
        rfl

end Hyperbola

end BeyondBox.Pairs
