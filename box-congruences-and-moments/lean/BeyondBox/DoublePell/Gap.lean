module

public import BeyondBox.DoublePell.Rank

/-!
# The least spacing is a consecutive gap
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {α x y : ℝ} {N : ℕ}

def gaps (α : ℝ) (N : ℕ) : Finset ℝ :=
  (first α N).offDiag.image (fun p => |p.1 - p.2|)

/-- Minimum consecutive gap through rank `N`, extended by zero for an empty gap set. -/
def δ (α : ℝ) (N : ℕ) : ℝ :=
  if h : (gaps α N).Nonempty then (gaps α N).min' h else 0

theorem mem_gaps (hx : x ∈ first α N) (hy : y ∈ first α N) (hne : x ≠ y) :
    |x-y| ∈ gaps α N :=
  mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hne⟩,rfl⟩

theorem δ_nonneg (α : ℝ) (N : ℕ) : 0 ≤ δ α N := by
  unfold δ
  split
  · next h =>
      obtain ⟨p,_,hp⟩ := mem_image.mp ((gaps α N).min'_mem h)
      rw [← hp]
      exact abs_nonneg _
  · exact le_rfl

theorem δ_le (hx : x ∈ first α N) (hy : y ∈ first α N) (hne : x ≠ y) :
    δ α N ≤ |x-y| := by
  have hm := mem_gaps hx hy hne
  rw [δ,dite_eq_left (show (gaps α N).Nonempty from ⟨_,hm⟩)]
  exact min'_le _ _ hm

theorem δ_pair (hα : 0 < α) (hi : Irrational α) (hN : 2 ≤ N) :
    ∃ x y : ℝ, x ∈ first α N ∧ y ∈ first α N ∧ x ≠ y ∧ δ α N = |x-y| := by
  obtain ⟨x,y,hx,hy,hne⟩ := one_lt_card_iff.mp (show 1 < (first α N).card by
    rw [(first_spec hα hi _).card]; exact hN)
  have hm : (gaps α N).Nonempty := ⟨_,mem_gaps hx hy hne⟩
  obtain ⟨⟨u,v⟩,hp,he⟩ := mem_image.mp ((gaps α N).min'_mem hm)
  obtain ⟨hu,hv,hne'⟩ := mem_offDiag.mp hp
  exact ⟨u,v,hu,hv,hne',by rw [δ,dite_eq_left hm]; exact he.symm⟩

/-- The minimizing levels are consecutive even in the full infinite spectrum. -/
theorem δ_consecutive (hα : 0 < α) (hi : Irrational α) (hN : 2 ≤ N) :
    ∃ x y : ℝ, x ∈ first α N ∧ y ∈ first α N ∧ x < y ∧ δ α N = y-x ∧
      ∀ z, IsLevel α z → x < z → y ≤ z := by
  suffices h : ∃ x y : ℝ, x ∈ first α N ∧ y ∈ first α N ∧ x < y ∧ δ α N = y-x by
    obtain ⟨x,y,hx,hy,hxy,hd⟩ := h
    refine ⟨x,y,hx,hy,hxy,hd,?_⟩
    intro z hz hxz
    by_contra! hzy
    have hm := δ_le ((first_spec hα hi N).down hy hz hzy.le) hx hxz.ne'
    rw [hd,abs_of_pos (sub_pos.mpr hxz)] at hm
    linarith
  obtain ⟨x,y,hx,hy,hne,hd⟩ := δ_pair hα hi hN
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨x,y,hx,hy,h,hd.trans (by rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)])⟩
  · exact ⟨y,x,hy,hx,h,hd.trans (abs_of_pos (sub_pos.mpr h))⟩

theorem δ_pos (hα : 0 < α) (hi : Irrational α) (hN : 2 ≤ N) : 0 < δ α N := by
  obtain ⟨_,_,_,_,h,he,_⟩ := δ_consecutive hα hi hN
  rw [he]
  exact sub_pos.mpr h

end BeyondBox.DoublePell
