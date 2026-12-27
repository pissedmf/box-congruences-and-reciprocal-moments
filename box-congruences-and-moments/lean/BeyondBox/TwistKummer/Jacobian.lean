module

public import BeyondBox.TwistKummer.Presentation
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# From independence at one parameter to the Jacobian and genus bounds
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistKummer

variable {E : Type*} [AddCommGroup E] {I : Type*} [Fintype I]
  {f : ℚ → ℚ}

/-- Group values are taken in one common geometric target after fixing
one square root for each twist. -/
structure Evaluation (E : Type*) [AddCommGroup E] where
  point : ℤ → ℚ → ℚ → E
  negate : ∀ d x y, point d x (-y) = -point d x y

def Independent (e : Evaluation E) (P : Points f I) : Prop :=
  ∀ c : Option I → ℤ, ∀ n : ℕ, n ≠ 0 →
    n • (∑ i, c i • e.point P.d (P.x i) (P.y i)) = 0 → ∀ i, c i = 0

/-- The geometric input for a normalized binary double cover. Only
the Jacobian universal property and faithful pullback of differentials
in characteristic zero are used. The chart values range over a common
regular open of the base. -/
structure JacobianData (e : Evaluation E) (genus : ℕ) (chart : Set (ChartValue f I)) where
  Jac : Type
  [group : AddCommGroup Jac]
  jac : Option I → Jac
  differential : Jac →+ (Fin genus → ℚ)
  faithful : Function.Injective differential
  constant : ∀ c : Option I → ℤ, ∑ i, c i • jac i = 0 →
    ∃ a : E, ∀ v ∈ chart, ∀ u : ℚ, u^2 = v.root^2 →
      ∑ i, c i • e.point (BeyondBox.GranvilleTwists.kernel v.F) (v.x i) (v.y u i) = a

attribute [instance] JacobianData.group

def JacobianInput (e : Evaluation E) (f : ℚ → ℚ) (I : Type*) [Fintype I] : Prop :=
  ∀ (g : ℕ) (Q : Presentation g I) (U : Set (ChartValue f I)),
    Q.Regular U → Nonempty (JacobianData e g U)

structure Cover (e : Evaluation E) (f : ℚ → ℚ) (I : Type*) [Fintype I] where
  genus : ℕ
  chart : Set (ChartValue f I)
  model : Presentation genus I
  regular : model.Regular chart
  hom : JacobianData e genus chart

namespace Cover

variable {e : Evaluation E} (C : Cover e f I)

def Specializes (P : Points f I) : Prop :=
  ∃ v ∈ C.chart, v.Specializes P

def Eligible (positive : Bool) : Prop :=
  LinearIndependent ℤ C.hom.jac ∧ Fintype.card (Option I) ≤ C.genus ∧
    (positive = true → ∃ v ∈ C.chart, 0 < v.F)

/-- Oddness turns constancy of a combination into two-torsion, which
an independent specialization excludes. -/
theorem independent_jac {P : Points f I} (hi : Independent e P) (hs : C.Specializes P) :
    LinearIndependent ℤ C.hom.jac := by
  obtain ⟨v, hv, hd, hx, hy⟩ := hs
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc
  obtain ⟨a, ha⟩ := C.hom.constant c hc
  have hpos := ha v hv v.root rfl
  have hneg := ha v hv (-v.root) (neg_sq v.root)
  have htwo : (2 : ℕ) • a = 0 := by
    have hm := hneg
    simp only [v.y_neg, e.negate, smul_neg, sum_neg_distrib, hpos] at hm
    rw [two_nsmul]
    exact (congrArg (a + ·) hm.symm).trans (add_neg_cancel a)
  apply hi c 2 (by decide)
  rw [hd, hx]
  rcases hy with h | h
  · rw [h, hpos, htwo]
  · rw [h, hneg, htwo]

/-- Characteristic-zero differentials give the genus obstruction without
constructing an isogeny decomposition of the full Jacobian. -/
theorem genus_bound (h : LinearIndependent ℤ C.hom.jac) : Fintype.card (Option I) ≤ C.genus := by
  have hz : LinearIndependent ℤ (fun i ↦ C.hom.differential (C.hom.jac i)) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc
    refine Fintype.linearIndependent_iff.mp h c (C.hom.faithful ?_)
    rw [map_sum, map_zero]
    simp only [map_zsmul]
    exact hc
  have hq : LinearIndependent ℚ (fun i ↦ C.hom.differential (C.hom.jac i)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp hz
  simpa only [Module.finrank_pi, Fintype.card_fin] using hq.fintype_card_le_finrank

theorem eligible {P : Points f I} (hi : Independent e P) (hs : C.Specializes P)
    {positive : Bool} (hp : positive = true → 0 < P.d) : C.Eligible positive := by
  have hj := C.independent_jac hi hs
  refine ⟨hj, C.genus_bound hj, ?_⟩
  obtain ⟨v, hv, h⟩ := hs
  exact fun he ↦ ⟨v, hv, v.sign h (hp he)⟩

end Cover

end BeyondBox.TwistKummer
