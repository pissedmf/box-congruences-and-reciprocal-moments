module

public import BeyondBox.HyperTranslate.Counting
public import BeyondBox.HyperCompletion.Loss
public import Mathlib.Data.ZMod.Units

/-!
# Applying the box hypothesis to longer intervals and nonintegral endpoints
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN segment_card)
open Pairs.Hyperbola
open HyperCompletion

variable {Q U V : ℕ} [NeZero Q] {c : ZMod Q} {L : ℕ → ℝ}

def pairs (c x y : ZMod Q) (U V : ℕ) :=
  (segmentN U ×ˢ segmentN V).filter fun p => (x+p.1)*(y+p.2) = c

theorem long_first (x y : ZMod Q) (hc : IsUnit c) (hu : Q ≤ U) (V : ℕ) :
    ((pairs c x y U V).card:ℝ) ≤ 2*((U:ℝ)*V/Q) := by
  have hi : (pairs c x y U V).card ≤ ((range (U/Q+1)) ×ˢ segmentN V).card := by
    refine card_le_card_of_injOn (fun p => (p.1 / Q, p.2)) ?_ ?_
    · intro p hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp h₁).2)), h₂⟩
    rintro ⟨u,v⟩ hp ⟨w,z⟩ hp' he
    obtain ⟨heq, rfl⟩ := Prod.mk.inj he
    have h₁ : (x+u)*(y+(v:ZMod Q)) = c := (mem_filter.mp hp).2
    have h₂ : (x+w)*(y+(v:ZMod Q)) = c := (mem_filter.mp hp').2
    have hunit : IsUnit (y+(v:ZMod Q)) :=
      isUnit_of_mul_isUnit_right (h₁.symm ▸ hc : IsUnit ((x+u)*(y+(v:ZMod Q))))
    have hmod := (ZMod.natCast_eq_natCast_iff' u w Q).mp
      (add_left_cancel (hunit.mul_right_cancel (h₁.trans h₂.symm)))
    have he' : u = w := by
      have he'' := Nat.mod_add_div u Q
      rw [heq, hmod, Nat.mod_add_div] at he''
      exact he''.symm
    exact Prod.ext he' rfl
  rw [card_product, card_range, segment_card] at hi
  have hq : (0:ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have h₁ : ((U/Q : ℕ):ℝ) ≤ (U:ℝ) / Q := Nat.cast_div_le
  have h₂ : 1 ≤ (U:ℝ) / Q := (one_le_div hq).mpr (by exact_mod_cast hu)
  refine (Nat.cast_le.mpr hi).trans ?_
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm := mul_le_mul_of_nonneg_right
    (show ((U/Q : ℕ):ℝ) + 1 ≤ 2*((U:ℝ)/Q) by linarith) (Nat.cast_nonneg (α:=ℝ) V)
  exact hm.trans_eq (by ring)

theorem box_any (hl : Subpower L) (h : BoxBound L) (hq : 1 < Q)
    (x y : ZMod Q) (hc : IsUnit c) (U V : ℕ) :
    ((pairs c x y U V).card:ℝ) ≤ 2*L Q*(1+(U:ℝ)*V/Q) := by
  have hlq := hl.1 Q hq.le
  have hu : 0 ≤ (U:ℝ)*V/Q := by positivity
  by_cases hshort : U ≤ Q ∧ V ≤ Q
  · refine (h Q hq c x y hc U V hshort.1 hshort.2).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine le_trans (b:=2*((U:ℝ)*V/Q)) ?_
    (mul_le_mul (by linarith) (by linarith) hu (by linarith))
  rcases le_total Q U with hU | hU
  · exact long_first x y hc hU V
  have he : (pairs c x y U V).card = (pairs c y x V U).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (by simp) (by simp)
    all_goals
      rintro ⟨u,v⟩ hp
      simp only [pairs, mem_filter, mem_product, Prod.swap_prod_mk] at hp ⊢
      exact ⟨hp.1.symm, (mul_comm _ _).trans hp.2⟩
  rw [he, mul_comm (U:ℝ) (V:ℝ)]
  exact long_first y x hc (le_of_not_ge (fun hv => hshort ⟨hU,hv⟩)) U

end BeyondBox.HyperTranslate
