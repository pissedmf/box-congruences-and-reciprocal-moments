module

public import BeyondBox.NewPoints.Closed
public import BeyondBox.NewPoints.Geometry
public import BeyondBox.NewPoints.Interval
public import BeyondBox.NewPoints.Lattice
public import BeyondBox.NewPoints.Galois

/-!
# Conditional bounds for degree-n closed points
-/

@[expose] public section

noncomputable section

open Finset Equiv BoxMoments.Geometry BeyondBox.MovingSupports BeyondBox.NewDiscriminant
open scoped Classical

namespace BeyondBox.NewPoints

/-- Transitive subgroups on the specified labelled set. -/
abbrev Transitive (n : ℕ) :=
  {H : Subgroup (Perm (Fin n)) // ∀ i j : Fin n, ∃ σ : H, (σ : Perm (Fin n)) i = j}

variable {n g : ℕ} {P L : Type} [Field L] [Algebra ℚ L] [IsAlgClosed L]
  {pairs : FixedPair → Prop} {R : Residues P n}

theorem Transitive.nontrivial (H : Transitive n) (hn : 2 ≤ n) : Nontrivial H.val := by
  obtain ⟨σ,hσ⟩ := H.property ⟨0,by omega⟩ ⟨1,hn⟩
  refine ⟨⟨σ,1,?_⟩⟩
  intro h
  rw [h] at hσ
  have h01 : (0:ℕ) = 1 := congrArg Fin.val hσ
  contradiction

def Transitive.exponent (H : Transitive n) (hn : 2 ≤ n) : ℝ :=
  letI := H.nontrivial hn
  b (subgroupIndex H.val)

abbrev AdmittedPoints (R : Residues P n) (L : Type) [Field L] [Algebra ℚ L] [IsAlgClosed L]
    (H : Transitive n) := {x // R.Admitted L H.val x}

/-- The geometric model for one transitive permutation group.
Neither a canonical pencil nor an Abel estimate is bundled into it. -/
structure Realization (pairs : FixedPair → Prop) (R : Residues P n)
    (L : Type) [Field L] [Algebra ℚ L] [IsAlgClosed L] (H : Transitive n) where
  supports : Type
  system : SupportSystem (AdmittedPoints R L H) supports
  height : AdmittedPoints R L H → ℝ
  geometry : CurveGeometry pairs (subgroupIndex H.val) n system (residueDisc R L H.val) height

section

variable (hn : 2 ≤ n) (D : ∀ H : Transitive n, Realization pairs R L H)
  (v : Inputs pairs) (ε : ℝ) (hε : 0 < ε)

include D v hε

/-- The first estimate and uniformity over all transitive subgroups
of the fixed symmetric group. -/
theorem uniform_points :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : Transitive n) (X : ℝ), 2 ≤ X →
      M R L H.val X ≤ C * X^(H.exponent hn + ε) := by
  refine Upper.uniform (f := fun H : Transitive n => M R L H.val)
    (e := fun H => H.exponent hn) ?_ ε hε
  intro H
  let := H.nontrivial hn
  exact (closed_points (D H).geometry.data v).2

/-- The canonical pencil gives a strict improvement, with no
uniform projective estimate. -/
theorem uniform_pencil
    (p : ∀ H, Pencil _ (D H).height (n+1) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : Transitive n) (X : ℝ), 2 ≤ X →
      M R L H.val X ≤ C * X^(H.exponent hn*n*(n+1)/(n*(n+1)+1:ℝ)+ε) := by
  refine Upper.uniform (f := fun H : Transitive n => M R L H.val)
    (e := fun H => H.exponent hn*n*(n+1)/(n*(n+1)+1:ℝ)) ?_ ε hε
  intro H
  let := H.nontrivial hn
  exact closed_elementary (D H).geometry.data v (p H)

/-- The refined estimate with the full degree and genus dependence.
The uniform projective estimate is an explicit additional input. -/
theorem uniform_abel {U V Z W : Type} {p : Projective V Z W}
    (hg : 2 ≤ g) (a : ∀ H, AbelGeometry (D H).system (D H).height p U (2*g-2))
    (hp : p.Estimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : Transitive n) (X : ℝ), 2 ≤ X →
      M R L H.val X ≤ C * X^(H.exponent hn*n/(n+g-1:ℝ)+ε) := by
  refine Upper.uniform (f := fun H : Transitive n => M R L H.val)
    (e := fun H => H.exponent hn*n/(n+g-1:ℝ)) ?_ ε hε
  intro H
  let := H.nontrivial hn
  have e : ((2*g-2 : ℕ):ℝ) = 2*g-2 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  have hA : Abel (D H).system (D H).height p U (2*g-2 : ℝ) := by
    rw [← e]
    exact (a H).data (by omega)
  exact closed_refined (D H).geometry.data v hg hA hp

end

end BeyondBox.NewPoints
