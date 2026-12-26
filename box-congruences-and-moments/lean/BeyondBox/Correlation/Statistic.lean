module

public import BeyondBox.Correlation.Poisson

/-!
# Counting clusters by unordered subsets of original indices
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

/-- A permutation-invariant statistic can be evaluated on subsets of the
original indices. Within a subset we enumerate by increasing original index. -/
def contribution (d k N : ℕ) (α : ℝ) (s : Finset ℕ) :=
  if h : s.card = k then
    test k (fun i => (N:ℝ)*Int.fract (α*(s.orderEmbOfFin h i:ℝ)^d))
  else 0

def statistic (d k N : ℕ) (α : ℝ) :=
  (∑ s ∈ powersetCard k (segmentN N), contribution d k N α s) / N

theorem count {S : Finset ℕ} (h : ∀ i ∈ S, (N:ℝ)*Int.fract (α*(i:ℝ)^d) ≤ radius)
    (hs : S ⊆ segmentN N) (k : ℕ) :
    ((S.card.choose k:ℕ):ℝ)/N ≤ statistic d k N α := by
  have he (s) (hh : s ∈ powersetCard k S) : contribution d k N α s = 1 := by
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp hh
    rw [contribution,dite_eq_left hk]
    exact cluster fun i =>
      ⟨mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _),
        h _ (hs (s.orderEmbOfFin_mem hk i))⟩
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    _ = ∑ _s ∈ powersetCard k S, (1:ℝ) := by simp
    _ = ∑ s ∈ powersetCard k S, contribution d k N α s :=
      sum_congr rfl (fun s hh => (he s hh).symm)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (powersetCard_mono hs)
      (fun _ _ _ => by unfold contribution; split; exact nonnegative _; exact le_rfl)

theorem binomial (hl : 2*k ≤ L) :
    (L:ℝ)^k ≤ (2:ℝ)^k*k.factorial*(L.choose k:ℝ) := by
  suffices L^k ≤ 2^k*k.factorial*L.choose k by exact_mod_cast this
  rw [mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range,← card_range k,← prod_const,← prod_const,card_range,← prod_mul_distrib]
  exact prod_le_prod (fun i hi => by have := mem_range.mp hi; omega)

end Correlation

end BeyondBox.Pairs
