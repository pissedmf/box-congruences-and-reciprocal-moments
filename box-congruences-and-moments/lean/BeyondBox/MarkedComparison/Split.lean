module

public import BeyondBox.MarkedComparison.Windows
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Option

/-!
# Peeling off one marked prime
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {ι : Type*} [Fintype ι]

def rest (P : Option ι → Finset ℕ) := Fintype.piFinset (fun i : ι => P (some i))

def subcell (P : Finset ℕ) (m a b : ℕ) := P.filter fun q => a < q*m ∧ q*m ≤ b

theorem split_band (P : Option ι → Finset ℕ) (F : (Option ι → ℕ) → ℝ) :
    ∑ p ∈ Fintype.piFinset P, F p =
      ∑ u ∈ rest P, ∑ q ∈ P none, F (fun i => Option.elim i q u) := by
  rw [← sum_product']
  refine sum_bij' (fun p _ => ((fun i => p (some i)), p none))
    (fun v _ i => Option.elim i v.2 v.1) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hp (some i),
      Fintype.mem_piFinset.mp hp none⟩
  · intro v hv
    refine Fintype.mem_piFinset.mpr fun i => ?_
    cases i with
    | none => exact (mem_product.mp hv).2
    | some i => exact Fintype.mem_piFinset.mp (mem_product.mp hv).1 i
  · intro p _
    funext i
    cases i <;> rfl
  · intro v _
    rfl
  · intro p _
    congr 1
    funext i
    cases i <;> rfl

theorem split_cell (P : Option ι → Finset ℕ) (a b h : ℕ) (F : ℕ → ℝ) :
    ∑ p ∈ cell (Fintype.piFinset P) a b, F ((∏ i, p i) * h) =
      ∑ u ∈ rest P, ∑ q ∈ subcell (P none) (∏ i, u i) a b, F (((∏ i, u i) * h) * q) := by
  rw [cell, sum_filter, split_band]
  refine sum_congr rfl fun u _ => ?_
  rw [subcell, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  simp only [Fintype.prod_option, Option.elim_none, Option.elim_some]
  rw [mul_assoc, mul_comm q ((∏ i, u i) * h)]

/-- Refinement into dyadic pieces can be chosen separately for each selected list. -/
theorem split_piece {δ : Type*} (P : Finset ℕ) (R : Finset δ) (piece : δ → Finset ℕ)
    (hp : P = R.biUnion piece) (hd : (R : Set δ).PairwiseDisjoint piece)
    (m a b : ℕ) (F : ℕ → ℝ) :
    ∑ q ∈ subcell P m a b, F q =
      ∑ r ∈ R, ∑ q ∈ subcell (piece r) m a b, F q := by
  simp only [subcell, sum_filter, hp, sum_biUnion hd]

end BeyondBox.MarkedComparison
