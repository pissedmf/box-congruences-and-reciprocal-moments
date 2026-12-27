module

public import BeyondBox.GranvilleCount.Residues
public import BeyondBox.GranvilleTwists.Arguments
public import Mathlib.Data.Rat.Defs

/-!
# Both signs of all primitive projective representatives
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleCount

open BeyondBox.GranvilleTwists

def rep : Option ℚ → Vector
  | none => (1,0)
  | some x => (x.num,x.den)

def signed (x : Option ℚ) (b : Bool) : Vector := if b then -rep x else rep x

def supHeight (v : Vector) : ℝ := max (v.1.natAbs:ℝ) (v.2.natAbs:ℝ)

theorem rep_primitive (x : Option ℚ) : content (rep x) = 1 := by
  cases x with
  | none => simp [content, rep]
  | some q => simpa [content, rep] using q.reduced.gcd_eq_one

theorem signed_primitive (x : Option ℚ) (b : Bool) : content (signed x b) = 1 := by
  cases b <;> simpa [signed, content] using rep_primitive x

theorem signed_height {p : Polynomial ℤ} {n : ℕ} (x : RArg p n) (b : Bool) :
    supHeight (signed x.val b) = rHeight x := by
  rcases x with ⟨_ | y, h⟩ <;> cases b <;>
    simp [supHeight, signed, rep, rHeight]

theorem rep_injective : Function.Injective rep := by
  rintro (_ | x) (_ | y) h
  · rfl
  · have := congrArg Prod.snd h
    simp [rep] at this
    have := y.den_nz
    omega
  · have := congrArg Prod.snd h
    simp [rep, x.den_nz] at this
  · simp only [rep, Prod.mk.injEq, Nat.cast_inj] at h
    have hn := h.1
    have hd := h.2
    rw [← Rat.mk'_num_den x, ← Rat.mk'_num_den y]
    congr

theorem rep_ne_neg (x y : Option ℚ) : rep x ≠ -rep y := by
  intro h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  cases x <;> cases y <;> simp only [rep, Prod.fst_neg, Prod.snd_neg] at h₁ h₂
  · omega
  · rename_i q
    have := q.den_nz
    omega
  · rename_i q
    have := q.den_nz
    omega
  · rename_i q r
    have := q.den_nz
    omega

theorem signed_injective {x y : Option ℚ} {b c : Bool}
    (h : signed x b = signed y c) : x = y ∧ b = c := by
  cases b <;> cases c <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true, neg_inj] at h
  · exact ⟨rep_injective h, rfl⟩
  · exact False.elim (rep_ne_neg x y h)
  · exact False.elim (rep_ne_neg y x h.symm)
  · exact ⟨rep_injective h, rfl⟩

theorem positive_rep {a b : ℤ} (h : content (a,b) = 1) (hb : 0 < b) :
    ∃ x : Option ℚ, rep x = (a,b) := by
  let x := Rat.mk' a b.natAbs (Int.natAbs_pos.mpr hb.ne').ne' h
  refine ⟨some x, ?_⟩
  change (a,(b.natAbs:ℤ)) = (a,b)
  rw [Int.natCast_natAbs, abs_of_pos hb]

theorem signed_surjective (v : Vector) (h : content v = 1) :
    ∃ x : Option ℚ, ∃ b : Bool, signed x b = v := by
  rcases v with ⟨a,b⟩
  rcases lt_trichotomy 0 b with hb | hb | hb
  · obtain ⟨x,hx⟩ := positive_rep h hb
    exact ⟨x,false,hx⟩
  · subst b
    have ha : a.natAbs = 1 := by simpa [content] using h
    rcases (show a = 1 ∨ a = -1 by omega) with h | h
    · exact ⟨none,false,by simp [signed, rep, h]⟩
    · exact ⟨none,true,by simp [signed, rep, h]⟩
  · obtain ⟨x,hx⟩ := positive_rep (a := -a) (b := -b)
      (by simpa [content] using h) (neg_pos.mpr hb)
    exact ⟨x,true,by simp [signed, hx]⟩

end BeyondBox.GranvilleCount
