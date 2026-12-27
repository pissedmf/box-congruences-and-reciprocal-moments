module

public import BeyondBox.MarkedComparison.Rows

/-!
# Turning adaptive coordinate intervals into exact multiplier cuts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Search.Labels

variable {ι κ γ : Type*} [Fintype ι] {S : Search κ} {t : Tag}

namespace Partition

/-- Integer endpoints represent real intervals by their first and last
eligible integer, with the empty case permitted. -/
structure Intervals (J : κ → Finset ℕ) (i : κ) (γ : Type*) where
  cells : (κ → ℕ) → Finset γ
  lower : (κ → ℕ) → γ → ℕ
  upper : (κ → ℕ) → γ → ℕ
  id : (κ → ℕ) → ℕ → γ
  ordered : ∀ y, ∀ c ∈ cells y, lower y c ≤ upper y c
  partition : ∀ y m c, (m ∈ J i ∧ id y m = c) ↔
    c ∈ cells y ∧ lower y c < m ∧ m ≤ upper y c

variable [Fintype κ] [DecidableEq κ] {J : κ → Finset ℕ} (A : S.Labels t (Option ι))

theorem positive_box (hJ : ∀ i x, x ∈ J i → 0 < x)
    (x : κ → ℕ) (hx : x ∈ Fintype.piFinset J) : 0 < ∏ i, x i :=
  prod_pos fun i _ => hJ i _ (Fintype.mem_piFinset.mp hx i)

theorem row_other (y : κ → ℕ) (hy : y ∈ A.rows (Fintype.piFinset J))
    {i : κ} (hi : i ≠ S.coord t.1) : y i ∈ J i := by
  obtain ⟨x,hx,p,_,rfl⟩ := A.row_source hy
  simp only [eraseAt, remove, ite_eq_right hi]
  exact Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i

theorem restore_box (y : κ → ℕ) (hy : y ∈ A.rows (Fintype.piFinset J)) (m : ℕ) :
    restore (S.coord t.1) y m ∈ Fintype.piFinset J ↔ m * y (S.coord t.1) ∈ J (S.coord t.1) := by
  constructor
  · intro h
    simpa using Fintype.mem_piFinset.mp h (S.coord t.1)
  · intro h
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases he : i = S.coord t.1
    · simpa [he] using h
    · simpa [restore,he] using row_other A y hy he

def fromBox (hJ : ∀ i x, x ∈ J i → 0 < x) (I : Intervals J (S.coord t.1) γ) :
    Partition A (Fintype.piFinset J) γ where
  cells := I.cells
  lo := fun y c => I.lower y c / y (S.coord t.1)
  hi := fun y c => I.upper y c / y (S.coord t.1)
  identify := fun y m => I.id y (m * y (S.coord t.1))
  ordered := fun y _ c hc => Nat.div_le_div_right (I.ordered y c hc)
  exactCell := by
    intro y hy p _ c
    have hp := A.row_pos (positive_box hJ) hy
    have hu : 0 < y (S.coord t.1) :=
      Nat.pos_of_dvd_of_pos (dvd_prod_of_mem y (mem_univ _)) hp
    rw [putAt,restore_box A y hy, I.partition, Nat.div_lt_iff_lt_mul hu, Nat.le_div_iff_mul_le hu]

end Partition

end BeyondBox.MarkedComparison
