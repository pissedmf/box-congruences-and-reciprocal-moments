module

public import BeyondBox.Taylor.Rule

/-!
# Finite chain rule under a rank-one family of derivations
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Jet
open scoped Classical

namespace BeyondBox.Taylor

variable {F : Type*} [Field F] {n m J : ℕ} {p q x y : F[X]}

variable [CharZero F] {D B : Derivation ℤ F F} {u v : F}

variable (G : Direction F)

def changeOf (B : Derivation ℤ F F) (J : ℕ) := expansion B J G.X - C G.X

omit [CharZero F] in
@[simp] theorem pointed (B : Derivation ℤ F F) (J : ℕ) :
    (changeOf G B J).eval 0 = 0 := by simp [changeOf]

omit [CharZero F] in
theorem first (B : Derivation ℤ F F) (hJ : 1 ≤ J) :
    (changeOf G B J).coeff 1 = B G.X := by
  rw [changeOf,coeff_sub,coeff _ _ hJ]
  simp [step]

theorem chain (hB : B ∈ G.allowed) (hu : G.Tangent u) (hn : n ≤ J) :
    Same n (expansion B J u) ((expansion G.delta J u).comp (changeOf G B J)) := by
  induction n generalizing u with
  | zero => apply Same.origin; simp
  | succ n ih =>
    apply Same.integrate (by simp)
    rw [derivative_comp]
    have hd : derivative (changeOf G B J) = derivative (expansion B J G.X) := by
      rw [changeOf,map_sub,derivative_C,sub_zero]
    rw [hd]
    refine (diff _ _ hn).trans ?_
    rw [hu _ hB]
    refine (product _ _ _ (Nat.le_of_succ_le hn)).trans ?_
    exact (diff _ _ hn).symm.mul ((ih hu.derive (Nat.le_of_succ_le hn)).trans
      ((diff _ _ hn).symm.comp (pointed G B J)))

theorem linear (hJ : 0 < J) : Same J (expansion G.delta J G.X) (C G.X + X) := by
  cases J with
  | zero => omega
  | succ J =>
    apply Same.integrate (by simp)
    rw [map_add,derivative_C,derivative_X,zero_add]
    have he := diff G.delta G.X (Nat.lt_succ_self J)
    rw [G.first,fixed (Derivation.map_one_eq_zero _),map_one] at he
    exact he

end BeyondBox.Taylor
