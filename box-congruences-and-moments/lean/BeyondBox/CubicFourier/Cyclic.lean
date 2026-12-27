module

public import BeyondBox.CubicFourier.Differences

/-!
# Passing first and second variation through periodization
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

variable {N : ℕ} [NeZero N]

def circle (N : ℕ) (I : Finset ℤ) (w : ℤ → ℂ) (z : ZMod N) :=
  ∑ n ∈ I, if (n : ZMod N) = z then w n else 0

def backward (w : ℤ → ℂ) (n : ℤ) := w (n - 1) - w n

def Supported (I : Finset ℤ) (w : ℤ → ℂ) := ∀ n, w n ≠ 0 → n ∈ I

def enlarged (I : Finset ℤ) := I ∪ I.image (fun n => n + 1)

theorem backward_support {I : Finset ℤ} {w : ℤ → ℂ} (h : Supported I w) :
    Supported (enlarged I) (backward w) := by
  intro n hn
  by_cases he : w n = 0
  · have hh : w (n - 1) ≠ 0 := by simpa [backward,he] using hn
    exact mem_union_right _ (mem_image.mpr ⟨n - 1,h _ hh,sub_add_cancel _ _⟩)
  exact mem_union_left _ (h _ he)


theorem circle_bound (I : Finset ℤ) (w : ℤ → ℂ) :
    ∑ z, ‖circle N I w z‖ ≤ ∑ n ∈ I, ‖w n‖ := by
  have h (z : ZMod N) : ‖circle N I w z‖ ≤
      ∑ n ∈ I with ((n : ℤ) : ZMod N) = z, ‖w n‖ := by
    rw [circle, ← sum_filter]
    exact norm_sum_le _ _
  exact (sum_le_sum fun z _ => h z).trans_eq (sum_fiberwise I (fun n : ℤ => (n : ZMod N)) _)

omit [NeZero N] in
theorem difference_circle {I : Finset ℤ} {w : ℤ → ℂ} (h : Supported I w) :
    difference (circle N I w) = circle N (enlarged I) (backward w) := by
  funext z
  have h₀ : (∑ n ∈ enlarged I, if (n : ZMod N) = z then w n else 0) = circle N I w z := by
    symm
    unfold circle
    refine sum_subset (show I ⊆ enlarged I from subset_union_left) (fun i _ hi => ?_)
    rw [show w i = 0 from Classical.byContradiction fun he => hi (h _ he)]
    simp
  have h₁ : (∑ n ∈ enlarged I, if (n : ZMod N) = z then w (n - 1) else 0) =
      circle N I w (z - 1) := by
    symm
    unfold circle
    refine sum_bij_ne_zero (fun n _ _ => n + 1)
      (fun n hn _ => mem_union_right _ (mem_image.mpr ⟨n,hn,rfl⟩))
      (fun _ _ _ _ _ _ => add_right_cancel) ?_ ?_
    · intro n _ hn
      have he : w (n - 1) ≠ 0 := fun e => hn (by simp [e])
      have ha : (n : ZMod N) = z := by by_contra hh; simp [hh] at hn
      exact ⟨n - 1,h _ he,by simpa [ha] using he,sub_add_cancel _ _⟩
    · intro n _ _
      simp only [Int.cast_add, Int.cast_one, eq_sub_iff_add_eq, add_sub_cancel_right]
  rw [difference, ← h₀, ← h₁, ← sum_sub_distrib, circle]
  refine sum_congr rfl fun n _ => ?_
  split <;> simp [backward]

structure Control (I : Finset ℤ) (w : ℤ → ℂ) (L M : ℝ) : Prop where
  support : Supported I w
  size : ∑ n ∈ I, ‖w n‖ ≤ M * L
  first : ∑ n ∈ enlarged I, ‖backward w n‖ ≤ M
  second : (∑ n ∈ enlarged (enlarged I), ‖backward (backward w) n‖) * L ≤ M

variable {I : Finset ℤ} {w : ℤ → ℂ} {L M : ℝ}


theorem Control.size_circle (h : Control I w L M) :
    ∑ z, ‖circle N I w z‖ ≤ M * L := (circle_bound I w).trans h.size

theorem Control.first_circle (h : Control I w L M) :
    ∑ z, jump (circle N I w) z ≤ M := by
  have he : ∑ z, jump (circle N I w) z =
      ∑ z, ‖difference (circle N I w) z‖ := by
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun z => ?_
    simp only [jump,difference,Equiv.coe_addRight,add_sub_cancel_right,norm_sub_rev]
  rw [he, difference_circle h.support]
  exact (circle_bound _ _).trans h.first

theorem Control.second_circle (h : Control I w L M) (hl : 0 ≤ L) :
    (∑ z, ‖difference (difference (circle N I w)) z‖) * L ≤ M := by
  rw [difference_circle h.support, difference_circle (backward_support h.support)]
  exact (mul_le_mul_of_nonneg_right (circle_bound _ _) hl).trans h.second

end BeyondBox.CubicFourier
