module

public import BeyondBox.Discs.Kernel

/-!
# Product formula with equal weighted path lengths

Fix the depth of the zero mark exactly. Other paths stop at equal
mass. The resulting clipped kernel is symmetric, so its weighted
column sums are the same as its weighted row sums.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Classical

namespace BeyondBox.Discs

variable {ι : Type*} [Fintype ι] {x y r s : ℝ}

namespace Kernel

variable (D : Kernel ι) {w t : ι → ℝ} {o b : ι}

theorem symmetric_of_le (hw : ∀ i, 0 < w i) (i j : ι)
    (hr : 0 ≤ r) (hs : r ≤ s) (h : D.mass w i r = D.mass w j s) :
    D.atDepth i j r = D.atDepth j i s := by
  rw [D.symm j i,D.clip i j _ _ hr hs]
  refine min_eq_right ?_
  rcases hs.eq_or_lt with rfl|hl
  · exact (D.bounds i j _ hr).2
  by_contra! he
  have ha : D.atDepth i j r = r := (D.clip i j _ _ hr hs).trans (min_eq_left he.le)
  have hb : D.mass w i r = D.mass w j r :=
    sum_congr rfl fun k _ => congrArg (w k * ·) (D.agree i j hr ha k)
  exact (D.strict hw j hr hl).ne (hb.symm.trans h)

structure Stops (w : ι → ℝ) (o : ι) where
  t : ι → ℝ
  nn : ∀ i, 0 ≤ t i
  common : ∀ i, D.mass w i (t i) = D.mass w o 1
  fixed : t o = 1

theorem stops (hw : ∀ i, 0 < w i) (o : ι) : Nonempty (D.Stops w o) := by
  have hp : 0 < D.mass w o 1 :=
    (mul_pos (hw o) one_pos).trans_le (D.lower hw _ zero_le_one)
  choose t ht h using fun i => D.depth hw i hp
  refine ⟨t,ht,h,?_⟩
  rcases lt_trichotomy (t o) 1 with hl|hl|hl
  · exact False.elim ((D.strict hw o (ht o) hl).ne (h o))
  · exact hl
  exact False.elim ((D.strict hw o zero_le_one hl).ne (h o).symm)

def variation (a : ι → ℝ) (i : ι) (r : ℝ) := ∑ j, a j * D.atDepth i j r

variable {D}

theorem Stops.symm (T : D.Stops w o) (hw : ∀ i, 0 < w i) (i j : ι) :
    D.atDepth i j (T.t i) = D.atDepth j i (T.t j) := by
  rcases le_total (T.t i) (T.t j) with ht|ht
  · exact D.symmetric_of_le hw i j (T.nn i) ht ((T.common i).trans (T.common j).symm)
  exact (D.symmetric_of_le hw j i (T.nn j) ht ((T.common j).trans (T.common i).symm)).symm

theorem Stops.column (T : D.Stops w o) (hw : ∀ i, 0 < w i) (j : ι) :
    ∑ i, w i * D.atDepth i j (T.t i) = D.mass w o 1 :=
  (sum_congr rfl (fun i _ => congrArg (w i * ·) (T.symm hw i j))).trans (T.common j)

theorem Stops.balance (T : D.Stops w o) (hw : ∀ i, 0 < w i)
    (a : ι → ℝ) (ha : ∑ j, a j = 0) :
    ∑ i, w i * D.variation a i (T.t i) = 0 := by
  simp only [variation,mul_sum]
  rw [sum_comm]
  have he (j) : ∑ i, w i * (a j * D.atDepth i j (T.t i)) = a j * D.mass w o 1 := by
    rw [← T.column hw j,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [← sum_mul,ha,zero_mul]

end Kernel

end BeyondBox.Discs
