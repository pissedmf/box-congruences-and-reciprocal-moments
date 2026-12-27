module

public import BeyondBox.QuotientLift.TwistedBox
public import BeyondBox.QuotientLift.OrbitDegree

/-!
# Prescribed-sign families and the denominator in Beyond Box Congruences
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open FieldProducts OAI.NumberTheory.Vojta

variable {G J I : Type*} [Group G] [Group J] [Finite G] [Finite I] [Nonempty I]

/-- Synthesis lines 2456–2461. The same lower bound holds with the
specified quotient and for all G-fields, counted once per isomorphism class. -/
theorem prescribed_sign (P : Problem G J I) (R : Ramification G P.q)
    (T : Places P.chart (R.arithmetic P.data.π) P.K) (v : TruncatedHeightInequality)
    (B : ∀ u, P.TwistedBox T u) :
    FieldLower (fieldCount (IsFixed P.proj P.q)) (10 / (9 * (Nat.card G : ℝ)))
        (Nat.card P.Orbit - 1) ∧
      FieldLower (fieldCount (HasGroup G)) (10 / (9 * (Nat.card G : ℝ)))
        (Nat.card P.Orbit - 1) :=
  ⟨P.twisted_lower R T v B,P.all_lower R T v (fun u ↦ (B u).toOrbitBox)⟩
end BeyondBox.QuotientLift
