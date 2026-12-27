module

public import BeyondBox.MarkedComparison.Geometric
public import BeyondBox.MarkedComparison.Geometry

/-!
# From a positive Cartesian box to chart support and endpoint bounds
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {κ ι γ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
  {S : Search κ} {t : Tag} {J : κ → Finset ℕ} {s : ℤ} {X : ℕ}

open Search.Labels

structure Ambient (J : κ → Finset ℕ) (s : ℤ) (X : ℕ) where
  ceiling : κ → ℕ
  origin : ℝ
  windows : ℕ
  bounds : ∀ i n, n ∈ J i → 1 ≤ n ∧ n ≤ ceiling i
  size : ∏ i, ceiling i ≤ X
  pos : 0 < origin
  upper : origin * 2^windows ≤ (X:ℝ) + s
  range : ∀ x ∈ Fintype.piFinset J, origin < (↑(∏ i, x i):ℝ) + s ∧
    (↑(∏ i, x i):ℝ) + s ≤ origin * 2^windows

namespace Ambient

variable (V : Ambient J s X)

include V in
theorem positive (i : κ) (n : ℕ) (h : n ∈ J i) : 0 < n := (V.bounds _ _ h).1

include V in
theorem product_bound (x : κ → ℕ) (hx : x ∈ Fintype.piFinset J) :
    (∏ i, x i) ∈ Icc 1 X := by
  refine mem_Icc.mpr ⟨Partition.positive_box V.positive x hx,?_⟩
  exact (prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    (fun i _ => (V.bounds i _ (Fintype.mem_piFinset.mp hx i)).2)).trans V.size

variable (A : S.Labels t (Option ι)) (I : Partition.Intervals J (S.coord t.1) γ)

theorem endpoint (hI : ∀ y, ∀ c ∈ I.cells y, I.upper y c ≤ V.ceiling (S.coord t.1))
    (y : κ → ℕ) (hy : y ∈ A.rows (Fintype.piFinset J)) (c : γ) (hc : c ∈ I.cells y) :
    (Partition.fromBox A V.positive I).hi y c * ∏ i, y i ≤ X := by
  rw [← prod_restore (S.coord t.1)]
  refine (prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_).trans V.size
  intro i _
  by_cases he : i = S.coord t.1
  · subst i
    rw [restore_self]
    exact (Nat.div_mul_le_self _ _).trans (hI y c hc)
  · simp only [restore,ite_eq_right he]
    exact (V.bounds i _ (Partition.row_other A y hy he)).2

theorem shifted {A : S.Labels t (Option ι)} (C : Partition A (Fintype.piFinset J) γ)
    (y : κ → ℕ) (hy : y ∈ A.rows (Fintype.piFinset J)) (c : γ) (hc : c ∈ C.cells y)
    (p : Option ι → ℕ)
    (hp : p ∈ (C.chart (Partition.positive_box V.positive)).values y c) :
    V.origin < (↑((∏ i, p i) * ∏ i, y i):ℝ) + s ∧
    (↑((∏ i, p i) * ∏ i, y i):ℝ) + s ≤ V.origin * 2^V.windows := by
  obtain ⟨h,h'⟩ := mem_filter.mp hp
  have ht := ((C.exactCell y hy p h c).mpr ⟨hc,h'⟩).1
  rw [← prod_restore (S.coord t.1)]
  exact V.range _ ht

end Ambient

end BeyondBox.MarkedComparison
