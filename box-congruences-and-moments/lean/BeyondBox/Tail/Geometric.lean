module

public import BeyondBox.Tail.Index

/-!
# A finite geometric sum for the two layer indices
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

variable {E F k K u c : ℝ} {n i : ℕ} {S : Finset ℕ}

def total (δ : ℝ) := 1/(1-exp (-(δ/16)))

theorem geometric (h : 0 < δ) (n : ℕ) :
    ∑ j ∈ range n, exp (-(δ/16))^j ≤ total δ := by
  have hi : exp (-(δ/16)) < 1 := exp_lt_one_iff.mpr (by linarith)
  rw [total,le_div_iff₀ (sub_pos.mpr hi),geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

def decay (δ k : ℝ) (p : ℕ × ℕ) :=
  exp (-(δ/16) * log (first k p * second p))

theorem split (δ k : ℝ) (p : ℕ × ℕ) :
    decay δ k p = exp (-(δ/16)*k) * (exp (-(δ/16))^p.1 * exp (-(δ/16))^p.2) := by
  rw [decay,first,second,← exp_add,log_exp,← exp_natCast_mul,← exp_natCast_mul,
    ← exp_add,← exp_add]
  congr 1
  ring

theorem series (h : 0 < δ) (k : ℝ) (s : Finset (ℕ × ℕ)) :
    ∑ p ∈ s, decay δ k p ≤ exp (-(δ/16)*k) * total δ^2 := by
  obtain ⟨n,hn⟩ := exists_nat_subset_range (s.image Prod.fst)
  obtain ⟨m,hm⟩ := exists_nat_subset_range (s.image Prod.snd)
  have hs : s ⊆ range n ×ˢ range m := fun p hp =>
    mem_product.mpr ⟨hn (mem_image_of_mem _ hp),hm (mem_image_of_mem _ hp)⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => (show 0 ≤ decay δ k p from (exp_pos _).le))).trans ?_
  simp only [sum_product,split,← Finset.mul_sum,← Finset.sum_mul]
  rw [sq]
  have hp : 0 ≤ total δ := (by simpa using geometric h 0)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (geometric h _) (geometric h _)
    (sum_nonneg fun j _ => by positivity) hp) (exp_pos _).le

end Tail

end BeyondBox.Pairs
