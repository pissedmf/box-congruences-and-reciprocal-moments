module

public import BeyondBox.DivisorTransfer.Pointwise

/-!
# A staircase decomposition of a decreasing subgraph
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

/-- The part of the subgraph on rows [x,x+X), strictly above y. -/
def stairs (f : ZMod q → ℝ) (g : ℕ → ℕ) (x X y : ℕ) : ℝ :=
  ∑ i ∈ range X, ∑ j ∈ range (g (x+i)-y),
    f (((x+i:ℕ):ZMod q)*((y:ZMod q)+1+j))

variable {f : ZMod q → ℝ} {g : ℕ → ℕ}
variable {b l z : ℕ}

omit [NeZero q] in
theorem stairs_one (f : ZMod q → ℝ) (g : ℕ → ℕ) (b l : ℕ) :
    stairs f g b 1 l = rect f b (l+1) 1 (g b-l) := by simp [stairs,rect]

omit [NeZero q] in
theorem stairs_add (f : ZMod q → ℝ) (g : ℕ → ℕ) (b X Y l : ℕ) :
    stairs f g b (X+Y) l = stairs f g b X l + stairs f g (b+X) Y l := by
  simp only [stairs, sum_range_add, add_assoc]

omit [NeZero q] in
theorem stairs_split (hg : Antitone g) (hl : l ≤ z) (hz : z ≤ g (b+X)) :
    stairs f g b X l = rect f b (l+1) X (z-l) + stairs f g b X z := by
  unfold stairs rect
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h : z ≤ g (b+i) := hz.trans (hg (Nat.add_le_add_left (mem_range.mp hi).le _))
  rw [show g (b+i)-l = z-l+(g (b+i)-z) by omega, sum_range_add]
  have he : (l:ZMod q)+1+(↑(z-l:ℕ):ZMod q) = z+1 := by
    rw [Nat.cast_sub hl]
    ring
  simp only [Nat.cast_add, ← add_assoc, he]

omit [NeZero q] in
theorem stairs_abs (hv : Variation f B) (hg : Antitone g) (hu : g b ≤ u)
    (l X : ℕ) : |stairs f g b X l| ≤ B*(1+(X:ℝ)*(↑(u-l:ℕ):ℝ)/q) := by
  refine le_trans ?_ (hv b (l+1) X (u-l))
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans ?_)
  simp only [Nat.cast_add]
  exact sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.sub_le_sub_right ((hg (Nat.le_add_right b i)).trans hu) l))
    (fun _ _ _ => abs_nonneg _)

end BeyondBox.DivisorTransfer
