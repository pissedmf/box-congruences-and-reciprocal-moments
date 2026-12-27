module

public import BeyondBox.TwistKummer.Specialization
public import BeyondBox.TwistKummer.AbelJacobi

/-!
# The Jacobian input restricted to geometric maps of a nonsplit cover
-/

@[expose] public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

namespace BeyondBox.TwistKummer.Geometric


variable {A B : ℤ} {g : ℕ} {I : Type*} {Q : Presentation g I}
  {e : 4*A^3 + 27*B^2 ≠ 0} {h : Q.Identities A B}

/-- Standard geometric factorization on a common open. All source
points are specified just by their parameter and the square root of
the fixed branch polynomial over the algebraic closure. -/
structure Factorization (e : 4*A^3 + 27*B^2 ≠ 0) (h : Q.Identities A B) where
  Hom : Type
  [group : AddCommGroup Hom]
  J : Type
  [groupJ : AddCommGroup J]
  jac : Option I → Hom
  pullback : Hom →+ (Fin g → ℚ)
  faithful : Function.Injective pullback
  action : Hom →+ (J →+ (curve A B).Point)
  base : Option I → (curve A B).Point
  abel : ℚ → K → J
  factor : ∀ t : ℚ, ∀ w : K, ∀ ht : Q.Domain t,
    ∀ hw : w^2 = ((Q.binary.branch.eval t : ℚ) : K), ∀ hn : w ≠ 0, ∀ i,
      Presentation.toPoint e h ht hw hn i = action (jac i) (abel t w) + base i

attribute [instance] Factorization.group Factorization.groupJ

def chartParameter (Q : Presentation g I) (v : ChartValue (cubic A B) I) :=
  if h : ∃ t, Q.At t v then h.choose else 0

theorem selected {v : ChartValue (cubic A B) I} (hv : ∃ t, Q.At t v) :
    Q.At (chartParameter Q v) v := by
  rw [chartParameter, dite_eq_left hv]
  exact hv.choose_spec

variable [Fintype I]

def Factorization.chart (D : Factorization e h)
    {U : Set (ChartValue (cubic A B) I)} (hu : ∀ v ∈ U, ∃ t : ℚ, Q.At t v) :
    AbelJacobi (evaluate e) g U where
  Hom := D.Hom
  J := D.J
  jac := D.jac
  pullback := D.pullback
  faithful := D.faithful
  action := D.action
  base := D.base
  abel v u := D.abel (chartParameter Q v) (Q.lift (chartParameter Q v) v u)
  factor v hv u hh i := by
    have ht := selected (hu v hv)
    exact (Presentation.specializes e h ht hh i).trans
      (D.factor _ _ (Presentation.Domain.of_at ht) (Presentation.lift_sq h ht hh)
        (Presentation.lift_ne ht hh) i)

def Universal (e : 4*A^3 + 27*B^2 ≠ 0) (I : Type*) : Prop :=
  ∀ (g : ℕ) (Q : Presentation g I) (h : Q.Identities A B),
    Nonempty (Factorization e h)

theorem Universal.principle (H : Universal e I) : JacobianPrinciple (evaluate e) A B I := by
  intro n R U hr hu
  obtain ⟨D⟩ := H n R hr
  exact ⟨D.chart hu⟩

end BeyondBox.TwistKummer.Geometric
