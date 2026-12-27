module

public import BeyondBox.CubicFourier.Main
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Data.Fintype.BigOperators

/-!
# Standard inputs about covers of the projective line
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicRows

open Polynomial Icosahedron

/-- An arbitrary cubic in Y with polynomial coefficients in X and constant
leading coefficient. The leading coefficient is required nonzero below. -/
structure Equation (k : Type) [Field k] where
  a : k[X]
  b : k[X]
  c : k[X]
  d : k

variable {k Ω K I : Type} [Field k] [Field Ω] [Field K]

def Equation.poly (P : Equation k) (ψ : k[X] →+* K) : K[X] :=
  C (ψ (C P.d)) * X ^ 3 + C (ψ P.c) * X ^ 2 + C (ψ P.b) * X + C (ψ P.a)

def Equation.disc (P : Equation k) (ι : k →+* Ω) (z : Ω) : Ω :=
  cubicDisc (P.a.eval₂ ι z) (P.b.eval₂ ι z) (P.c.eval₂ ι z) (ι P.d)

def Equation.value (P : Equation k) (x y : k) :=
  P.a.eval x + P.b.eval x * y + P.c.eval x * y ^ 2 + P.d * y ^ 3

def Equation.fibre [Fintype k] (P : Equation k) (x : k) :=
  univ.filter fun y => P.value x y = 0

/-- Transitivity of the geometric generic fibre in a common splitting
extension, expressed invariantly under any labelling of the roots. -/
def Transitive (ι : k →+* Ω) (P : I → Equation k) : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra Ω[X] K] [IsFractionRing Ω[X] K]
    [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (x : I → Fin 3 → L), (∀ i, Function.Injective (x i)) →
    (∀ i z, aeval z ((P i).poly ((algebraMap Ω[X] K).comp (mapRingHom ι))) = 0 ↔
      ∃ a, z = x i a) →
    ∀ a b : I → Fin 3, ∃ g : Gal(L/K), ∀ i, g (x i (a i)) = x i (b i)

def layer {k : Type} (n : ℕ) (f : Fin n → Option k) (x : Option k) :=
  univ.filter fun i => f i = x

variable {p : ℕ} [Fact p.Prime]

/-- The standard theorems are stated for arbitrary cubics and arbitrary finite
index types. Curve labels stand for smooth projective geometrically connected
curves, and covers for finite separable maps to the projective line of the
specified degree. Points of the rational source are enumerated by Fin. -/
structure Library (ι : ZMod p →+* Ω) where
  Curve : Type
  genus : Curve → ℕ
  points : Curve → ℕ
  Cover : Curve → ℕ → Type
  projection : ∀ {C n}, Cover C n → Fin (points C) → Option (ZMod p)
  geometric : ∀ {C n}, Cover C n → Option Ω → ℕ
  /-- The simple-root open is finite étale. Transitive geometric monodromy
  gives a geometrically integral cover and hence a smooth completion. -/
  completion : ∀ (I : Type) [Fintype I] (P : I → Equation (ZMod p)) (E : Finset Ω),
    (∀ i, (P i).d ≠ 0) → (∀ i, ∀ z ∉ E, (P i).disc ι z ≠ 0) →
    Transitive ι P → ∃ C : Curve, ∃ f : Cover C (3 ^ Fintype.card I),
      (∀ z ∉ E, geometric f (some z) = 3 ^ Fintype.card I) ∧
      (∀ x, ι x ∉ E → Nonempty
        (↥(layer (points C) (projection f) (some x)) ≃ (∀ i, ↥((P i).fibre x))))
  /-- A finite morphism of degree n has at most n points in a rational fibre. -/
  fibre_cap : ∀ {C n} (f : Cover C n) (x : Option (ZMod p)),
    #(layer (points C) (projection f) x) ≤ n
  /-- In degree below the characteristic every ramification index is tame.
  Each branch value contributes degree minus the number of geometric points. -/
  riemann_hurwitz : ∀ {C n} (f : Cover C n) (E : Finset Ω), 0 < n → n < p →
    (∀ z ∉ E, geometric f (some z) = n) →
    2 * genus C + 2 * n = 2 + (n - geometric f none) + ∑ z ∈ E, (n - geometric f (some z))
  hasse_weil : ∀ C : Curve,
    |(points C : ℝ) - ((p : ℝ) + 1)| ≤ 2 * genus C * Real.sqrt p

def Standard : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ι : ZMod p →+* Ω),
    Nonempty (Library ι)

end BeyondBox.CubicRows
