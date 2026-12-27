module

public import BeyondBox.UniformLittlewood.Window
public import BeyondBox.UniformLittlewood.Digits

/-!
# C10. Infinite coding by successive legal descendants
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

/-- A common schedule for all branches of the construction. -/
structure Schedule where
  P : ℕ → Set ℝ
  L : ℕ → ℕ
  start : ℕ
  s : ℝ
  pos : 0 < s
  small : s < 1
  mono : Monotone L
  large : ∀ n ≥ start, 3 ≤ L n
  ample : ∀ n ≥ start, ((2:ℝ)^(L n)) ^ s ≤ 2^(L n - 2)
  sparse : ∀ n ≥ start, Scarce P n (L n)

/-- At each vertex, `T` contains all constraints from the preceding window. -/
structure Node (A : Schedule) where
  n : ℕ
  z : ℝ
  T : Set ℝ
  late : A.start ≤ n
  ready : 4 * (rejected n (A.L n) z T).card ≤ 2^(A.L n)

variable {A : Schedule}

namespace Node

def allowed (u : Node A) := survivors A.P u.n (A.L u.n) (A.L (u.n+A.L u.n)) u.z u.T

def radix (u : Node A) : ℕ := 2^(A.L u.n - 2)

def cell (u : Node A) := tile u.n u.z

theorem radix_two (u : Node A) : 2 ≤ u.radix := by
  have h := A.large u.n u.late
  exact (show (2:ℕ) = 2^1 by rfl).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ A.L u.n - 2))

theorem radix_eq (u : Node A) : 4*u.radix = 2^(A.L u.n) := by
  unfold radix
  have h := A.large u.n u.late
  rw [show (4:ℕ) = 2^2 by decide, ← pow_add, show 2+(A.L u.n-2) = A.L u.n by omega]

theorem enough (u : Node A) : 2*u.radix ≤ u.allowed.card := by
  have hh : 2^(A.L u.n) ≤ 2*u.allowed.card :=
    survivors_many u.ready (A.sparse u.n u.late) (by have := A.large u.n u.late; omega)
      (A.mono (Nat.le_add_right _ _))
  rw [← u.radix_eq] at hh
  omega

theorem legal (u : Node A) {i : ℕ} (hi : i < u.radix) :
    alternate u.allowed i ∈ u.allowed :=
  alternate_mem ((Nat.mul_lt_mul_of_pos_left hi (by decide : 0 < 2)).trans_le u.enough)

theorem valid (u : Node A) {i : ℕ} (hi : i < u.radix) :
    alternate u.allowed i < 2^(A.L u.n) :=
  mem_range.mp (mem_sdiff.mp (u.legal hi)).1

def descend (u : Node A) (i : ℕ) (hi : i < u.radix) : Node A where
  n := u.n+A.L u.n
  z := child (A.L u.n) u.z (alternate u.allowed i)
  T := window A.P u.n (A.L u.n)
  late := u.late.trans (Nat.le_add_right _ _)
  ready := by
    apply le_of_not_gt
    intro h
    exact (mem_sdiff.mp (u.legal hi)).2 (mem_union.mpr <|
      Or.inr (mem_filter.mpr ⟨mem_range.mpr (u.valid hi),h⟩))

theorem subset (u : Node A) {i : ℕ} (hi : i < u.radix) :
    (u.descend i hi).cell ⊆ u.cell := sub_tile (u.valid hi)

theorem avoids (u : Node A) {i : ℕ} (hi : i < u.radix) {y : ℝ}
    (hy : y ∈ (u.descend i hi).cell) : y ∉ u.T := by
  intro h
  exact (mem_sdiff.mp (u.legal hi)).2 (mem_union.mpr <|
    Or.inl (mem_filter.mpr ⟨mem_range.mpr (u.valid hi),y,hy,h⟩))

theorem fits (u : Node A) (x : Input) : digit u.radix x < u.radix :=
  digit_lt (by have := u.radix_two; omega) x

def next (u : Node A) (x : Input) := u.descend (digit u.radix x) (u.fits x)

theorem cell_eq (u : Node A) : u.cell =
    Set.Icc (u.z / 2^u.n) ((u.z+1) / 2^u.n) := by
  ext y
  change (u.z ≤ 2^u.n*y ∧ 2^u.n*y ≤ u.z+1) ↔ _
  rw [Set.mem_Icc,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity),mul_comm]

end Node

def advance (w : Node A × Input) : Node A × Input :=
  (w.1.next w.2, tailDigit w.1.radix w.2)

def Follows (u : Node A) (x : Input) (y : ℝ) : Prop :=
  ∀ n : ℕ, y ∈ (advance^[n] (u,x)).1.cell

theorem Follows.here {u : Node A} {x : Input} {y : ℝ} (h : Follows u x y) :
    y ∈ u.cell := h 0

theorem Follows.next {u : Node A} {x : Input} {y : ℝ} (h : Follows u x y) :
    Follows (u.next x) (tailDigit u.radix x) y := fun n => h (n+1)

end BeyondBox.UniformLittlewood
