module

public import BeyondBox.TwistRank.Galois
public import BeyondBox.TwistRank.Diagonal
public import Mathlib.Algebra.Module.ZMod

/-!
# Diagonalization of the four torsion coordinates
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.TwistRank

abbrev TorsionRows (M : ℕ) := (ZMod M × ZMod M) × (ZMod M × ZMod M)

/-- The lifted lattice in the multiplicity coordinate. -/
def preimageLattice {M : ℕ} (L : AddSubgroup (ZMod M × ZMod M)) :
    AddSubgroup (ℤ × ℤ) where
  carrier := {x | ((x.1 : ZMod M),(x.2 : ZMod M)) ∈ L}
  zero_mem' := by simp; exact L.zero_mem
  add_mem' := by
    rintro ⟨x,y⟩ ⟨z,w⟩ hx hy
    change (((x+z : ℤ) : ZMod M),((y+w : ℤ) : ZMod M)) ∈ L
    rw [Int.cast_add,Int.cast_add]
    exact L.add_mem hx hy
  neg_mem' := by
    rintro ⟨x,y⟩ hx
    change (((-x : ℤ) : ZMod M),((-y : ℤ) : ZMod M)) ∈ L
    rw [Int.cast_neg,Int.cast_neg]
    exact L.neg_mem hx

/-- One unimodular integral change of multiplicity coordinates, on both
rows at once. Membership in the kernel is then entrywise divisibility. -/
def Diagonal {M : ℕ} (S : AddSubgroup (TorsionRows M)) : Prop :=
  ∃ a b u v d e : ℤ, a*u+b*v = 1 ∧ 0 < d ∧ 0 < e ∧ d ∣ (M : ℤ) ∧ e ∣ (M : ℤ) ∧
    ∀ x y z w : ℤ, (((x : ZMod M),(y : ZMod M)),((z : ZMod M),(w : ZMod M))) ∈ S ↔
      (d ∣ a*x+b*y ∧ e ∣ u*y-v*x) ∧ (d ∣ a*z+b*w ∧ e ∣ u*w-v*z)

theorem kernel_diagonal {M : ℕ} (S : AddSubgroup (TorsionRows M)) (hM : 0 < M)
    (hG : GaloisFacts S M) : Diagonal S := by
  have hz : ∀ x ∈ S, M • x = 0 := by
    rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ _
    change ((M • x,M • y),(M • z,M • w)) = ((0,0),(0,0))
    simp [nsmul_eq_mul]
  obtain ⟨L,hL⟩ := hG.common hM hz
  have hd : ∀ a b : ℤ, (a*M,b*M) ∈ preimageLattice L := by
    intro a b
    change (((a*(M:ℤ) : ℤ) : ZMod M),((b*(M:ℤ) : ℤ) : ZMod M)) ∈ L
    simp
    exact L.zero_mem
  obtain ⟨a,b,u,v,d,e,h,hd',he',hdm,hem,diag⟩ :=
    diagonal_lattice _ _ (by exact_mod_cast hM) hd
  refine ⟨a,b,u,v,d,e,h,hd',he',hdm,hem,?_⟩
  intro x y z w
  rw [hL]
  exact and_congr (diag x y) (diag z w)

end BeyondBox.TwistRank
