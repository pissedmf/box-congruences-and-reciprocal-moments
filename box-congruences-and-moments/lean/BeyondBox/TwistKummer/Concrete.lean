module

public import BeyondBox.TwistKummer.Atlas
public import BeyondBox.TwistKummer.NoLine
public import BeyondBox.TwistKummer.Counts
public import BeyondBox.TwistKummer.MordellWeil
public import BeyondBox.TwistKummer.AbelJacobi
public import BeyondBox.TwistKummer.Canonical
public import BeyondBox.TwistKummer.Geometric

/-!
# Signed twists with the projective canonical height and geometric group law
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.TwistKummer


variable {A B : ℤ} {I : Type*} [Fintype I] {admitted : Datum → Prop}

/-- Remaining geometric inputs. Pair strata use the inverse image of
the diagonal on the base. On the graph of the deck involution the
separation cost is zero. The smooth model and its height comparisons
are external, as are normalization and the two named arithmetic inputs. -/
structure Inputs (pairs : Datum → Prop) (h : 4*A^3 + 27*B^2 ≠ 0) (I : Type*) [Fintype I] where
  J : Type
  Γ : Type
  proper : Set (Kummer (cubic A B)) → Prop
  strata : Strata J pairs proper projectHeight Kummer.distance
  curves : Curves Γ I proper
  lattice : ∀ d : ℤ, Squarefree d → Nonempty (MordellWeil (cubic A B) d)
  abel : JacobianPrinciple (Geometric.evaluate h) A B I

variable {h : 4*A^3 + 27*B^2 ≠ 0}

def Inputs.geometry (G : Inputs admitted h I) : Geometry admitted A B I (Geometric.evaluate h) where
  J := G.J
  Γ := G.Γ
  proper := G.proper
  δ := Kummer.distance
  strata := G.strata
  atlas := Kummer.atlas _
  curves := G.curves
  fixed := fixedTwists_of_mordellWeil I G.lattice
  noLine := no_line_of_discriminant h
  jacobians := G.abel.universal.jacobians

def tuples (h : 4*A^3 + 27*B^2 ≠ 0) (I : Type*) [Fintype I] (positive : Bool)
    (c X : ℝ) : Finset (Points (cubic A B) I) :=
  candidates I (Geometric.evaluate h) positive (Duplication.canonical_comparison h) c X

theorem mem_tuples {positive : Bool} {c X : ℝ} {P : Points (cubic A B) I} :
    P ∈ tuples h I positive c X ↔
      Independent (Geometric.evaluate h) P ∧ (positive = true → 0 < P.d) ∧
      |(P.d:ℝ)| ≤ X ∧ ∀ i, Duplication.canonical A B P.d (P.x i) (P.y i) ≤ c * Real.log X := by
  rw [tuples, mem_candidates, Search, Valid, and_assoc]

/-- D06 support for all twists detected by an independent ordered family. -/
theorem Inputs.twists [Nonempty I] (G : Inputs admitted h I) (hv : Truncated admitted)
    (positive : Bool) {c : ℝ} (hc : 0 < c) :
    Supported (fun X ↦ (tuples h I positive c X).image Points.d)
      (fun t : Admissible (Geometric.evaluate h) (cubic A B) I positive ↦ fun X ↦
        ((tuples h I positive c X).filter (Uses t)).image Points.d) :=
  BeyondBox.TwistKummer.twists G.geometry hv positive (Duplication.canonical_comparison h) hc

/-- In rank two the exceptional estimate controls all ordered pairs,
including each common sign as a separate choice. -/
theorem Inputs.pairs (G : Inputs admitted h Unit) (hv : Truncated admitted)
    (positive : Bool) {c : ℝ} (hc : 0 < c) :
    Supported (tuples h Unit positive c)
      (fun t : Admissible (Geometric.evaluate h) (cubic A B) Unit positive ↦ fun X ↦
        (tuples h Unit positive c X).filter (Uses t)) :=
  ordered_pairs G.geometry hv positive (Duplication.canonical_comparison h) hc

end BeyondBox.TwistKummer
