module

public import BeyondBox.TwistRank.Kernel
public import BeyondBox.TwistRank.Polarization
public import BeyondBox.TwistRank.Spectrum

/-!
# Genus two and the principally polarized square
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.TwistRank

/-- The geometric dictionary for the second curve. Elements of J
represent principally polarized surfaces. The first field records
an isogeny kernel, with the standard identification of the quotient
for a product of torsion subgroups. The second is the description of
principal polarizations via the Rosati involution. -/
structure SquareGeometry (J : Type*) where
  isogenous : J → Prop
  square : J → Prop
  decomposable : J → Prop
  kernel : ∀ j, isogenous j → ∃ M : ℕ, 0 < M ∧
    ∃ S : AddSubgroup (TorsionRows M), GaloisFacts S M ∧ (Diagonal S → square j)
  rosati : ∀ j, square j → ∃ a b d : ℤ, 0 < a ∧ a*d-b^2 = 1 ∧
    ∀ x y z w : ℤ, x*w-y*z = 1 → quad a b d x y = 1 → quad a b d z w = 1 →
      a*x*z+b*(x*w+y*z)+d*y*w = 0 → decomposable j

variable {J T : Type*} (G : SquareGeometry J)

theorem SquareGeometry.rigidity (j : J) (h : G.isogenous j) : G.square j := by
  obtain ⟨M, hm, S, hS, he⟩ := G.kernel j h
  exact he (kernel_diagonal _ hm hS)

theorem SquareGeometry.decomposition (j : J) (h : G.isogenous j) :
    G.decomposable j := by
  obtain ⟨a,b,d,ha,hd,hp⟩ := G.rosati j (G.rigidity j h)
  obtain ⟨x,y,z,w,he,h₁,h₂,h₃⟩ := identity_basis a b d ha hd
  exact hp x y z w he h₁ h₂ h₃

/-- Two independent maps out of a genus-two curve give a surface
isogenous to the square. The canonical principal polarization on a
smooth curve's Jacobian is indecomposable. -/
def JacobianInput (S : T → Shape 2) : Prop :=
  ∀ t, (S t).genus = 2 → ∃ j, G.isogenous j ∧ ¬G.decomposable j

theorem genus_three_le (S : T → Shape 2) (h : JacobianInput G S) (t : T) :
    3 ≤ (S t).genus := by
  have := (S t).rank_le
  by_contra! h'
  obtain ⟨j, hj, hnd⟩ := h t (by omega)
  exact hnd (G.decomposition j hj)

end BeyondBox.TwistRank
