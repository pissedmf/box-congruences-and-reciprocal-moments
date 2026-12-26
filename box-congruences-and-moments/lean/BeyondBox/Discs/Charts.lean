module

public import BeyondBox.Discs.Kernel

/-!
# Finite and reciprocal charts of the Gauss point

The coordinates are divided into two disjoint charts. Repeated zeros
and poles are allowed, including coincident points on a chart.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Classical

namespace BeyondBox.Discs

variable {ι : Type*} [Fintype ι] {x y r s : ℝ}

structure Order (F : Type*) [Field F] where
  v : F → ℝ
  neg : ∀ x, v (-x) = v x
  add : ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (v x) (v y) ≤ v (x+y)

namespace Order

variable {F : Type*} [Field F] (v : Order F)

def common (x y : F) (r : ℝ) := if x=y then r else min r (max 0 (v.v (x-y)))

theorem nn (x y : F) (hr : 0 ≤ r) : 0 ≤ v.common x y r ∧ v.common x y r ≤ r := by
  unfold common
  split
  · exact ⟨hr,le_rfl⟩
  exact ⟨le_min hr (le_max_left _ _),min_le_left _ _⟩

theorem comm (x y : F) (r : ℝ) : v.common x y r = v.common y x r := by
  rw [common,common,← neg_sub x y,v.neg,eq_comm (a := x)]

theorem triangle (x y z : F) (hr : 0 ≤ r) :
    min (v.common x y r) (v.common y z r) ≤ v.common x z r := by
  by_cases hx : x = y
  · subst y
    exact min_le_right _ _
  by_cases hy : y = z
  · subst y
    exact min_le_left _ _
  by_cases hz : x = z
  · rw [show v.common x z r = r by simp [common,hz]]
    exact (min_le_left _ _).trans (v.nn _ _ hr).2
  have he := v.add (x-y) (y-z) (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)
    (by simpa using sub_ne_zero.mpr hz)
  rw [sub_add_sub_cancel] at he
  rw [common,common,common,ite_eq_right hx,ite_eq_right hy,ite_eq_right hz]
  refine le_min ((min_le_left _ _).trans (min_le_left _ _)) ?_
  have hh := max_le_max (le_refl (0:ℝ)) he
  rw [max_min_distrib_left] at hh
  exact le_trans (min_le_min (min_le_right _ _) (min_le_right _ _)) hh

variable (c : ι → Bool) (x : ι → F)

def discs : Kernel ι where
  atDepth i j r := if c i = c j then v.common (x i) (x j) r else 0
  self _ _ _ := by simp [common]
  bounds i j r hr := by
    split
    · exact v.nn _ _ hr
    exact ⟨le_rfl,hr⟩
  symm i j r := by rw [v.comm]; simp only [eq_comm (a := c i)]
  clip i j r s hr hs := by
    by_cases h : c i = c j
    · simp only [ite_eq_left h,common]
      split
      · exact (min_eq_left hs).symm
      rw [← min_assoc,min_eq_left hs]
    simp [h,min_eq_right hr]
  triangle i j k r hr := by
    have hn : 0 ≤ if c i = c k then v.common (x i) (x k) r else 0 := by
      split
      · exact (v.nn _ _ hr).1
      exact le_rfl
    by_cases h : c i = c j
    · by_cases h' : c j = c k
      · rw [ite_eq_left h,ite_eq_left h',ite_eq_left (h.trans h')]
        exact v.triangle _ _ _ hr
      rw [ite_eq_right h']
      exact (min_le_right _ _).trans hn
    rw [ite_eq_right h]
    exact (min_le_left _ _).trans hn
  continuous i j := by
    unfold common
    by_cases h : c i = c j
    · by_cases he : x i = x j
      · simp [h,he]
        exact continuous_id
      simp only [ite_eq_left h,ite_eq_right he]
      exact continuous_id.min continuous_const
    simp [h,continuous_const]

end Order

end BeyondBox.Discs
