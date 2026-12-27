module

public import BeyondBox.TwistFrames.Basic

/-!
# The primitive signed-quartic square-part weight
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLong

open BeyondBox.TwistFrames BeyondBox.TwistAsymptotic

/-- First minima can have either sign. Nonprimitive points must have zero
weight, since taking multiples changes the square part by a square. -/
def weight (A B : ℤ) (v : Vec) : ℝ :=
  if VPrim v ∧ Q A B v ≠ 0 then (squarePart |Q A B v| : ℝ) else 0

variable {A B : ℤ} {v : Vec}

theorem weight_of_pos (hp : VPrim v) (hq : 0 < Q A B v) :
    weight A B v = (sq A B v : ℝ) := by
  rw [weight, ite_eq_left ⟨hp, hq.ne'⟩, abs_of_pos hq, TwistFrames.sq]

theorem weight_support (hw : 1 ≤ weight A B v) : VPrim v ∧ Q A B v ≠ 0 := by
  by_contra hn
  rw [weight, ite_eq_right hn] at hw
  norm_num at hw

theorem part_split {n : ℤ} (hn : n ≠ 0) :
    0 < squarePart |n| ∧ ∃ d : ℕ, Squarefree d ∧
      n.natAbs = d * squarePart |n| ^ 2 := by
  obtain ⟨m, d, he, hd⟩ := exists_sq_mul_squarefree n.natAbs
  have hm : 0 < m := by
    by_contra! h
    have hzero : m = 0 := by omega
    rw [hzero, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
    exact (Int.natAbs_pos.mpr hn).ne he
  have hs : isSquarePart |n| m := by
    refine ⟨hm, d, hd, ?_⟩
    rw [← Int.natCast_natAbs, ← he, mul_comm]
    push_cast
    rfl
  rw [squarePart_eq hs]
  exact ⟨hm, d, hd, he.symm.trans (mul_comm _ _)⟩

theorem one_le_weight (hp : VPrim v) (hq : Q A B v ≠ 0) : 1 ≤ weight A B v := by
  rw [weight, ite_eq_left ⟨hp, hq⟩]
  exact_mod_cast Nat.succ_le_of_lt (part_split hq).1

/-- The sup height is integral. -/
def size (v : Vec) : ℕ := max v.1.natAbs v.2.natAbs

theorem size_cast (v : Vec) : (size v : ℝ) = H v := by simp [size, H, Nat.cast_max]

theorem height_one (hv : v ≠ 0) : 1 ≤ H v := by
  rw [← size_cast]
  suffices h : 1 ≤ size v by exact_mod_cast h
  by_contra! h
  have hh : size v ≤ 0 := by omega
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hh
  exact hv (Prod.ext (show v.1 = 0 by omega) (show v.2 = 0 by omega))

end BeyondBox.TwistLong
