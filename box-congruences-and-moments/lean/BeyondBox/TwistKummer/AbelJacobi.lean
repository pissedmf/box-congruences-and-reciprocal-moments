module

public import BeyondBox.TwistKummer.Jacobian
public import BeyondBox.TwistKummer.Identities

/-!
# Factoring the odd maps through a geometric Abel–Jacobi map
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistKummer

variable {E I : Type*} [AddCommGroup E] [Fintype I] {e : Evaluation E}
  {f : ℚ → ℚ} {g : ℕ} {U : Set (ChartValue f I)}

/-- Standard universal-property input. Fixing a base point over the
algebraic closure gives a common Abel–Jacobi class and one translation
for each map. Hom is the group of rational homomorphisms to the elliptic
curve and J is the group of geometric points of the Jacobian. -/
structure AbelJacobi (e : Evaluation E) (g : ℕ) (U : Set (ChartValue f I)) where
  Hom : Type
  [group : AddCommGroup Hom]
  J : Type
  [groupJ : AddCommGroup J]
  jac : Option I → Hom
  pullback : Hom →+ (Fin g → ℚ)
  faithful : Function.Injective pullback
  action : Hom →+ (J →+ E)
  base : Option I → E
  abel : ChartValue f I → ℚ → J
  factor : ∀ v ∈ U, ∀ u : ℚ, u^2 = v.root^2 → ∀ i,
    e.point (BeyondBox.GranvilleTwists.kernel v.F) (v.x i) (v.y u i) =
      action (jac i) (abel v u) + base i

attribute [instance] AbelJacobi.group AbelJacobi.groupJ

namespace AbelJacobi

variable (D : AbelJacobi e g U)

def evaluate (P : D.J) : D.Hom →+ E where
  toFun φ := D.action φ P
  map_zero' := by simp
  map_add' φ ψ := by simp

/-- A zero Jacobian combination leaves only the sum of translations. -/
theorem relation (c : Option I → ℤ) (hc : ∑ i, c i • D.jac i = 0)
    {v : ChartValue f I} (hv : v ∈ U) {u : ℚ} (hu : u^2 = v.root^2) :
    ∑ i, c i • e.point (BeyondBox.GranvilleTwists.kernel v.F) (v.x i) (v.y u i) =
      ∑ i, c i • D.base i := by
  have h := congrArg (D.evaluate (D.abel v u)) hc
  rw [map_sum, map_zero] at h
  simp only [map_zsmul] at h
  simp only [D.factor v hv u hu, smul_add, sum_add_distrib]
  exact (congrArg (· + ∑ i, c i • D.base i) h).trans (zero_add _)

def data : JacobianData e g U where
  Jac := D.Hom
  jac := D.jac
  differential := D.pullback
  faithful := D.faithful
  constant c hc := ⟨∑ i, c i • D.base i, fun _ hv _ hu ↦ D.relation c hc hv hu⟩

end AbelJacobi

def UniversalProperty (e : Evaluation E) (f : ℚ → ℚ) (I : Type*) [Fintype I] : Prop :=
  ∀ (g : ℕ) (Q : Presentation g I) (U : Set (ChartValue f I)),
    Q.Regular U → Nonempty (AbelJacobi e g U)

theorem UniversalProperty.jacobians (h : UniversalProperty e f I) : JacobianInput e f I := by
  intro n Q S hs
  obtain ⟨D⟩ := h n Q S hs
  exact ⟨D.data⟩

/-- The standard geometric input is only needed for actual identities
of rational functions on a geometrically nonsplit binary cover. -/
def JacobianPrinciple (e : Evaluation E) (A B : ℤ) (I : Type*) [Fintype I] : Prop :=
  ∀ (g : ℕ) (Q : Presentation g I) (U : Set (ChartValue (cubic A B) I)),
    Q.Identities A B → (∀ v ∈ U, ∃ t : ℚ, Q.At t v) →
      Nonempty (AbelJacobi e g U)

theorem JacobianPrinciple.universal {A B : ℤ} (h : JacobianPrinciple e A B I) :
    UniversalProperty e (cubic A B) I := by
  intro n Q S hs
  exact h n Q S (Q.identities hs) hs.1

end BeyondBox.TwistKummer
