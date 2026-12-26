module

public import BeyondBox.Tail.Rows

/-!
# Returning from row discrepancies to actual rectangles
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Divisor BeyondBox.Pairs.Fourier
open scoped ContDiff Topology

namespace Dilation

variable {A B C D X δ t l q k K c u ε : ℝ} {r : ℚ} {Y i n : ℕ} {S : Finset ℕ}

def sample (r : ℚ) (u c X D : ℝ) :=
  hits r u (c/X) ⌊D*X^2⌋₊

theorem row_hits (hi : 0 < i) (hu : i*Y ≤ ⌊D*X^2⌋₊) (r : ℚ) (u c : ℝ) :
    row (sample r u c X D) Y i = hits ((r:ℝ)*i) u (c/X) Y := by
  ext v
  simp only [row,sample,hits,segmentN,mem_filter,mem_Icc,times]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  rintro ⟨hv,ht⟩
  exact ⟨hv,⟨Nat.mul_pos hi hv.1,(Nat.mul_le_mul_left i hv.2).trans hu⟩,ht⟩

theorem discrepancy (r : ℚ) (X D u c : ℝ)
    (hs : ∀ i ∈ S, 0 < i ∧ i*n ≤ ⌊D*X^2⌋₊) :
    |((region (sample r u c X D) S (segmentN n)).card:ℝ) - S.card*(n*(c/X))| ≤
    ∑ i ∈ S, Tail.error r u (c/X) n i := by
  rw [by_rows,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl ?_)
  intro i hi
  rw [row_hits (hs i hi).1 (hs i hi).2]
  rfl

theorem product_cut (h : A*B ≤ D*X^2) (ha : (i:ℝ) ≤ A) (hb : (n:ℝ) ≤ B) :
    i*n ≤ ⌊D*X^2⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_mul]
  exact (mul_le_mul ha hb (Nat.cast_nonneg _) ((Nat.cast_nonneg i).trans ha)).trans h

theorem rectangle (m : Tail.Rows C X δ K r) (h : Tail.Box C X k A B)
    (hk : 0 ≤ k) (hc : 0 < c) (hu : c ≤ C) (hd : A*B ≤ D*X^2)
    (hs : ∀ i ∈ S, 0 < i ∧ (i:ℝ) ≤ A) (hn : (n:ℝ) ≤ B) (u : ℝ) :
    |((region (sample r u c X D) S (segmentN n)).card:ℝ) - S.card*(n*(c/X))| ≤
    8*exp k*S.card + K*X*exp (-(δ/16)*k) := by
  have he (i) (hi : i ∈ S) := And.intro (hs i hi).1 (product_cut hd (hs i hi).2 hn)
  exact (discrepancy r X D u c he).trans (m h hk hc hu hn hs u)

end Dilation

end BeyondBox.Pairs
