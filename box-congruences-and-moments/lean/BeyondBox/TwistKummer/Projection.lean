module

public import Mathlib.Data.Rat.Squarefree
public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The affine Kummer map and its fibres
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistKummer


variable {I : Type*} {f : ℚ → ℚ}

/-- An ordered tuple on a single squarefree twist, away from two-torsion.
The distinguished first index is none. -/
@[ext] structure Points (f : ℚ → ℚ) (I : Type*) where
  d : ℤ
  x : Option I → ℚ
  y : Option I → ℚ
  squarefree : Squarefree d
  on_twist : ∀ i, (d : ℚ) * y i ^ 2 = f (x i)
  nz : ∀ i, y i ≠ 0

/-- The off-branch affine locus of the double cover. -/
@[ext] structure Kummer (f : ℚ → ℚ) where
  u : ℚ
  v : ℚ
  z : ℚ
  equation : z ^ 2 = f u * f v
  nz : z ≠ 0

namespace Points

variable (P Q : Points f I)

theorem d_ne : (P.d : ℚ) ≠ 0 := by exact_mod_cast P.squarefree.ne_zero

theorem same_twist {i j : Option I} (h : P.x i = Q.x j) : P.d = Q.d := by
  refine Rat.sq_mul_squarefree_unique P.squarefree Q.squarefree (P.y i) (Q.y j) (P.nz i) ?_
  rw [mul_comm, P.on_twist, h, ← Q.on_twist, mul_comm]

def project (i : I) : Kummer f where
  u := P.x none
  v := P.x (some i)
  z := P.d * P.y none * P.y (some i)
  equation := by
    rw [← P.on_twist, ← P.on_twist]
    ring
  nz := mul_ne_zero (mul_ne_zero P.d_ne (P.nz _)) (P.nz _)

theorem same_twist_of_project {i : I} (h : P.project i = Q.project i) : P.d = Q.d :=
  P.same_twist Q (i := none) (j := none) (congrArg Kummer.u h)

/-- The common sign is recorded by one Boolean. -/
def orientation : Bool := decide (0 < P.y none)

theorem eq_of_projects [Nonempty I] (h : P.project = Q.project)
    (ho : P.orientation = Q.orientation) : P = Q := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hx : P.x = Q.x := by
    funext j
    cases j with
    | none => exact congrArg Kummer.u (congrFun h i)
    | some j => exact congrArg Kummer.v (congrFun h j)
  have hd := P.same_twist_of_project Q (congrFun h i)
  have hy : P.y none = Q.y none := by
    have hs : P.y none ^ 2 = Q.y none ^ 2 := by
      apply mul_left_cancel₀ P.d_ne
      rw [P.on_twist, hx, hd, Q.on_twist]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h' | h'
    · exact h'
    · have hiff : 0 < P.y none ↔ 0 < Q.y none := by
        have hor : decide (0 < P.y none) = decide (0 < Q.y none) := ho
        constructor
        · intro ht
          exact of_decide_eq_true (hor.symm.trans (decide_eq_true ht))
        · intro ht
          exact of_decide_eq_true (hor.trans (decide_eq_true ht))
      rcases lt_or_gt_of_ne (P.nz none) with ht | ht
      · have : 0 < Q.y none := by linarith
        exact (ht.not_ge (hiff.mpr this).le).elim
      · have := hiff.mp ht
        linarith
  refine Points.ext hd hx ?_
  funext j
  cases j with
  | none => exact hy
  | some j =>
    have hz : (P.d : ℚ) * P.y none * P.y (some j) =
        (Q.d : ℚ) * Q.y none * Q.y (some j) := congrArg Kummer.z (congrFun h j)
    rw [hd, hy] at hz
    exact mul_left_cancel₀ (mul_ne_zero Q.d_ne (Q.nz _)) hz

/-- The finite-to-one counting interface, valid for distinct twists in
all ranks and for the original ordered pairs in rank two. -/
def ReadsPair {D : Type*} (read : Points f I → D) : Prop :=
  ∀ (P Q : Points f I) (i : I), P.project i = Q.project i →
    P.orientation = Q.orientation → read P = read Q

theorem reads_twist : ReadsPair (Points.d : Points f I → ℤ) :=
  fun P Q _ h _ ↦ P.same_twist_of_project Q h

theorem reads_ordered_pair : ReadsPair (id : Points f Unit → Points f Unit) := by
  intro P Q i hi ho
  exact P.eq_of_projects Q (funext fun j ↦ (Subsingleton.elim i j) ▸ hi) ho

end Points

end BeyondBox.TwistKummer
