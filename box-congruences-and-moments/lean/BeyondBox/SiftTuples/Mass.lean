module

public import BeyondBox.SiftTuples.Brun
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A finite signed measure calculation for exceptional sets
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {X Y : Type*}

/-- Push a nonnegative or signed weight forward, retaining only labels in the codomain. -/
def push (A : Finset X) (f : X → Y) (w : X → ℝ) (y : Y) : ℝ :=
  ∑ x ∈ A, if f x = y then w x else 0

theorem push_one (A : Finset X) (f : X → Y) (y : Y) :
    push A f (fun _ => 1) y = ((A.filter fun x => f x = y).card : ℝ) := by
  simp only [push, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem push_total [Fintype Y] (A : Finset X) (f : X → Y) (w : X → ℝ) :
    ∑ y, push A f w y = ∑ x ∈ A, w x := by
  unfold push
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp

theorem push_sum (A : Finset X) (B : Finset Y) (f : X → Y) (w : X → ℝ)
    (g : Y → ℝ) (hf : ∀ x ∈ A, f x ∈ B) :
    ∑ y ∈ B, g y * push A f w y = ∑ x ∈ A, g (f x) * w x := by
  unfold push
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  simp [mul_ite, hf x hx]

theorem push_contraction (A : Finset X) (B : Finset Y) (f : X → Y) (w v : X → ℝ) :
    (∑ y ∈ B, |push A f w y - push A f v y|) ≤ ∑ x ∈ A, |w x - v x| := by
  unfold push
  simp_rw [← sum_sub_distrib]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  calc
    _ = ∑ y ∈ B, if f x = y then |w x - v x| else 0 := by
      refine sum_congr rfl fun y _ => ?_
      by_cases h : f x = y <;> simp [h]
    _ ≤ _ := by
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact abs_nonneg _

/-- Once the mass on a core is controlled, only the reference tail is needed. -/
theorem with_reference_tail [Fintype X] (A : Finset X) {f g : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hm : ∑ x, f x = ∑ x, g x) :
    (∑ x, |f x - g x|) ≤
      2 * ((∑ x ∈ A, |f x - g x|) + ∑ x ∈ Aᶜ, g x) := by
  have ha : (∑ x ∈ Aᶜ, |f x - g x|) ≤ (∑ x ∈ Aᶜ, f x) + ∑ x ∈ Aᶜ, g x := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun x _ => by
      rw [abs_le]
      constructor <;> linarith [hf x, hg x]
  have hb : (∑ x ∈ A, g x) - (∑ x ∈ A, f x) ≤ ∑ x ∈ A, |f x - g x| := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun x _ => by rw [abs_sub_comm]; exact le_abs_self _
  rw [← sum_add_sum_compl A f, ← sum_add_sum_compl A g] at hm
  rw [← sum_add_sum_compl A]
  linarith

/-- A pointwise bound relative to `w` need only hold on the core. -/
theorem core_error [Fintype X] (A : Finset X) {f w : X → ℝ} {H E T : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hw : ∀ x, 0 ≤ w x)
    (hm : ∑ x, f x = H) (hn : ∑ x, w x = 1)
    (hE : 0 ≤ E) (h : ∀ x ∈ A, |f x - H * w x| ≤ E * w x)
    (ht : ∑ x ∈ Aᶜ, w x ≤ T) :
    (∑ x, |f x - H * w x|) ≤ 2 * (E + H * T) := by
  have hH : 0 ≤ H := hm ▸ sum_nonneg (fun x _ => hf x)
  have hc : (∑ x ∈ A, |f x - H * w x|) ≤ E := by
    refine (sum_le_sum h).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right hE ((sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun x _ _ => hw x)).trans_eq hn)
  refine (with_reference_tail A hf (fun x => mul_nonneg hH (hw x)) ?_).trans ?_
  · rw [← mul_sum, hm, hn, mul_one]
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (add_le_add hc (mul_le_mul_of_nonneg_left ht hH)) (by norm_num)

end BeyondBox.SiftTuples
