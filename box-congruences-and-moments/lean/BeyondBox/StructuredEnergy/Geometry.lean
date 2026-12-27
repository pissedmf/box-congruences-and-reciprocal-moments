module

public import BeyondBox.StructuredEnergy.Critical
public import BeyondBox.StructuredEnergy.Path
public import BeyondBox.ExpansionReduction.Base

/-!
# Geometric inputs and the exclusion of paths on good projected differences
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

open scoped Polynomial.Bivariate

open BeyondBox.ExpansionReduction

variable {K : Type*} [Field K]

/-- The outer degree after scaling captures the maximum total degree. -/
def Nonlinear (F : K[X][Y]) : Prop := 1 < (scale F).natDegree

/-- Normalization of an integral curve admitting a polynomial map. The
parameter field here is algebraically closed, so no descent is required. -/
def PlaneLuroth (K : Type*) [Field K] : Prop :=
  ∀ (F : K[X][Y]) (d : ℕ), Irreducible F → Nonlinear F → BoxDeg F d →
    ¬ PathFree F →
    ∃ P Q : K[X], 0 < P.natDegree ∧ P.natDegree ≤ Q.natDegree ∧ Q.natDegree ≤ 2*d ∧
      (∀ a b : K, P ≠ C a * Q + C b) ∧
      ((∀ x y : K, value F x y = 0 → ∃ u, P.eval u = x ∧ Q.eval u = y) ∨
        (∀ x y : K, value F x y = 0 → ∃ u, P.eval u = y ∧ Q.eval u = x))

/-- Smooth plane source, degree of the image, and the universal property of
normalization. The last field gives integral pullback data if the image
admits a path. It makes no assertion that the projected curve is path-free. -/
def SmoothProjection (K : Type*) [Field K] : Prop :=
  ∀ (P Q : K[X]) (t : K), 0 < P.natDegree → P.natDegree ≤ Q.natDegree →
    (X ^ Q.natDegree - 1 : K[X]).Separable →
    (∀ u v : K, Q.eval u - Q.eval v = t →
      Q.derivative.eval u ≠ 0 ∨ Q.derivative.eval v ≠ 0) →
    ∃ F : K[X][Y], Irreducible F ∧ BoxDeg F (Q.natDegree ^ 2) ∧
      (∀ u v : K, Q.eval u - Q.eval v = t → value F (P.eval u) (P.eval v) = 0) ∧
      (¬ PathFree F → Nonempty (Pullback P Q t))

variable [DecidableEq K] {P Q : K[X]} {d : ℕ} {S A B : Finset K} {t : K} {R : ℝ}

def planeSites (A B : Finset K) (F : K[X][Y]) : Finset (K × K) :=
  (A ×ˢ B).filter fun w => value F w.1 w.2 = 0

/-- A local geometric point bound. Over prime fields this is obtained from
the projected-curve hypothesis and conjugate intersection. -/
def GeometricBound (A B : Finset K) (d : ℕ) (R : ℝ) : Prop :=
  ∀ F : K[X][Y], Irreducible F → PathFree F → BoxDeg F d →
    ((planeSites A B F).card : ℝ) ≤ R

theorem good_image (proj : SmoothProjection K) (hp : 0 < P.natDegree)
    (hk : P.natDegree ≤ Q.natDegree) (hd : Q.natDegree ≤ d)
    (hc : (Q.natDegree : K) ≠ 0) (hn : ∀ a b : K, P ≠ C a * Q + C b)
    (ha : ∀ x ∈ S, P.eval x ∈ A) (pc : GeometricBound A A (d^2) R)
    (ht : t ∉ crit Q - crit Q) :
    ((pairImage S P Q t).card : ℝ) ≤ R := by
  obtain ⟨F,hir,hbox,hm,hpull⟩ := proj P Q t hp hk (X_pow_sub_one_separable_iff.mpr hc)
    (no_critical_pair hc ht)
  have hf : PathFree F := by
    by_contra h
    obtain ⟨L⟩ := hpull h
    obtain ⟨a,b,he⟩ := L.affine hp hk hc
    exact hn a b he
  have hs : pairImage S P Q t ⊆ planeSites A A F := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hu,hv⟩ := mem_product.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha _ hu, ha _ hv⟩,hm _ _ he⟩
  have hd' := Nat.pow_le_pow_left hd 2
  exact (Nat.cast_le.mpr (card_le_card hs)).trans
    (pc _ hir hf ⟨hbox.1.trans hd',hbox.2.trans hd'⟩)

end BeyondBox.StructuredEnergy
