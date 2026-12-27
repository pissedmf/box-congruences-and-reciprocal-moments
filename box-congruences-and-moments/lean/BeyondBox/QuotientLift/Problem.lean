module

public import BeyondBox.QuotientLift.Extension
public import BeyondBox.QuotientLift.Quadratic

/-!
# Canonical choices from a fixed extension and quotient field
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open IntermediateField

/-- A group extension by a nonempty finite power of A₅ and a fixed
Galois field realizing its quotient. No splitting is assumed. -/
structure Problem (G J I : Type*) [Group G] [Group J] where
  proj : G →* J
  onto : Surjective proj
  kernel : (I → A5) ≃* proj.ker
  M : Inside
  finite : FiniteDimensional ℚ M
  galois : IsGalois ℚ M
  mark : Gal(M/ℚ) ≃* J

variable {G J I : Type*} [Group G] [Group J]

namespace Problem

variable (P : Problem G J I)

def q : ΓQ →* J :=
  haveI := P.galois
  restrict P.M P.mark

lemma onto_q : Surjective P.q := by
  have := P.galois
  exact restrict_surjective _ _

lemma open_q : OpenKernel P.q := by
  have := P.galois
  have := P.finite
  exact restrict_open _ _

lemma fixed : fixedField P.q.ker = P.M := by
  have := P.galois
  exact restrict_field _ _

variable [Finite I]

def data : Coordinates G J I := Factors.coordinates P.proj P.kernel P.onto

abbrev Orbit := P.data.Orbit

def chart : P.data.Chart P.q P.Orbit := P.data.chart P.q P.onto_q

/-- The intermediate field of the stabilizer of the distinguished factor. -/
def K (u : P.Orbit) : Type := P.chart.orbitField u

instance field (u : P.Orbit) : Field (P.K u) :=
  inferInstanceAs (Field (P.chart.orbitField u))

instance numberField (u : P.Orbit) : NumberField (P.K u) := by
  unfold K
  exact @NumberField.mk _ _ (SubsemiringClass.instCharZero (P.chart.orbitField u))
    (P.chart.orbitField_finite u P.open_q)

lemma subfield (u : P.Orbit) : P.chart.orbitField u ≤ P.M :=
  (P.chart.orbitField_le u).trans_eq P.fixed

/-- The element defining the stabilizer sign class has its square in
the orbit field and lies in the given quotient extension. -/
theorem quadratic (u : P.Orbit) :
    ∃ α : Qbar, α ≠ 0 ∧ α ∈ P.M ∧ α^2 ∈ P.chart.orbitField u ∧
      ∀ t ∈ P.chart.stabilizer u, t α = if P.chart.signAt u t = 1 then α else -α := by
  simpa only [P.fixed] using P.chart.square_root u P.open_q

end Problem

open IntermediateField

namespace Problem

variable {G I : Type*} [Group G]

/-- The exact normal-subgroup formulation of the fixed quotient problem. -/
def of_normal (A : Subgroup G) [A.Normal] (e : (I → A5) ≃* A)
    (M : Inside) [FiniteDimensional ℚ M] [IsGalois ℚ M] (mark : Gal(M/ℚ) ≃* (G ⧸ A)) :
    Problem G (G ⧸ A) I where
  proj := QuotientGroup.mk' A
  onto := QuotientGroup.mk'_surjective A
  kernel := e.trans (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' A).symm)
  M := M
  finite := inferInstance
  galois := inferInstance
  mark := mark

end Problem
end BeyondBox.QuotientLift
