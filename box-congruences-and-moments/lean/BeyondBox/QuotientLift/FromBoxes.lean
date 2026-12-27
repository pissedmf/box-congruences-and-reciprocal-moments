module

public import BeyondBox.QuotientLift.Counting
public import BeyondBox.QuotientLift.OrbitBox
public import BeyondBox.FieldProducts.Density

/-!
# The conditional lower bound from orbitwise weighted boxes
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

variable {G J I Γ U : Type*} [Group G] [Group J] [Group Γ]
variable {D : Coordinates G J I} {q : Γ →* J}

open Filter NumberField OAI.NumberTheory.Vojta FieldProducts

variable [Finite G] [Finite I] [Fintype U] [Nonempty U]
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]
variable {C : D.Chart q U} {L : Arithmetic D.π q}

abbrev Ideals (K : U → Type) [∀ u, Field (K u)] [∀ u, NumberField (K u)]
    (P : ∀ u, Ideal (𝓞 (K u)) → Prop) (u : U) :=
  {I : Ideal (𝓞 (K u)) // P u I}

/-- D04, Theorem 2, denominator. Here the degree, the ideal family and
the arithmetic conditions may vary independently from orbit to orbit. -/
theorem fixed_quotient (v : TruncatedHeightInequality) (hq : Surjective q) (hc : OpenKernel q)
    (K : U → Type) [∀ u, Field (K u)] [∀ u, NumberField (K u)]
    (P : ∀ u, Ideal (𝓞 (K u)) → Prop) (B : ∀ u, OrbitBox (K u) (P u))
    (F : Families C L (Ideals K P)) (hn : ∀ u x, F.norm u x = Ideal.absNorm x.val)
    (N : ℝ → ℝ) (count : Families.Counts L N) :
    FieldLower N (10/(9 * (Nat.card G : ℝ))) (Fintype.card U - 1) := by
  apply F.lower hq hc _ N count
  intro u
  have he : F.norm u = fun x ↦ Ideal.absNorm x.val := funext (hn u)
  rw [he]
  exact (B u).abundant v
end BeyondBox.QuotientLift
