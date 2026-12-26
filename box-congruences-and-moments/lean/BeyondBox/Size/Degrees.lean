module

public import BeyondBox.Size.Polarization
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Tactic.LinearCombination

/-!
# The consecutive-product progression has distinct degrees
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Size

variable {k K L : Type*} [Field k] [Field K] [Field L] {r W : ℕ}

abbrev Index (r W : ℕ) := Option (Fin r × Fin W)

def products {R : Type*} [CommRing R] (p : Fin (r+1) → R) : Index r W → R
  | none => p (Fin.last r)^W
  | some (i,j) => p i.castSucc ^ (W-j.val) * p i.succ ^ j.val

def cost (d : Fin (r+1) → ℕ) : Index r W → ℕ
  | none => d (Fin.last r) * W
  | some (i,j) => d i.castSucc * (W-j.val) + d i.succ * j.val

variable {d : Fin (r+1) → ℕ}

theorem between (h : StrictMono d) (i : Fin r) (j : Fin W) :
    d i.castSucc * W ≤ cost d (some (i,j)) ∧
      cost d (some (i,j)) < d i.succ * W := by
  have hi := h (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  rw [cost]
  constructor
  · have he := Nat.mul_le_mul_right j.val hi.le
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left (d i.castSucc) j.isLt.le
    omega
  have hh := Nat.mul_lt_mul_of_pos_right hi (Nat.sub_pos_of_lt j.isLt)
  rw [Nat.mul_sub,Nat.mul_sub] at hh
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left (d i.succ) j.isLt.le
  omega

theorem separated (h : StrictMono d) (i m : Fin r) (j t : Fin W) (hi : i < m) :
    cost d (some (i,j)) < cost d (some (m,t)) := by
  have he : i.succ ≤ m.castSucc := hi
  exact (between h i j).2.trans_le ((Nat.mul_le_mul_right W (h.monotone he)).trans
    (between h m t).1)

theorem strict (h : StrictMono d) (i : Fin r) (j t : Fin W) (hj : j < t) :
    cost d (some (i,j)) < cost d (some (i,t)) := by
  have hi := h (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have hh := Nat.mul_lt_mul_of_pos_right hi (Nat.sub_pos_of_lt (show j.val < t.val from hj))
  rw [Nat.mul_sub,Nat.mul_sub] at hh
  rw [cost,cost,Nat.mul_sub,Nat.mul_sub]
  have := Nat.mul_le_mul_left (d i.castSucc) j.isLt.le
  have := Nat.mul_le_mul_left (d i.castSucc) t.isLt.le
  have := Nat.mul_le_mul_left (d i.succ) (show j.val ≤ t.val from hj.le)
  omega

theorem distinct (h : StrictMono d) : Function.Injective (cost (W := W) d) := by
  have h₁ (i : Fin r) (j : Fin W) : cost d (some (i,j)) < d (Fin.last r)*W :=
    (between h i j).2.trans_le (Nat.mul_le_mul_right W (h.monotone (Fin.le_last _)))
  rintro (_|⟨i,j⟩) (_|⟨m,t⟩) he
  · rfl
  · exact ((h₁ _ _).ne he.symm).elim
  · exact ((h₁ _ _).ne he).elim
  rcases lt_trichotomy i m with hi|rfl|hi
  · exact ((separated h _ _ _ _ hi).ne he).elim
  · rcases lt_trichotomy j t with hj|rfl|hj
    · exact ((strict h _ _ _ hj).ne he).elim
    · rfl
    exact ((strict h _ _ _ hj).ne he.symm).elim
  exact ((separated h _ _ _ _ hi).ne he.symm).elim

end BeyondBox.Size
