module

public import BeyondBox.StructuredEnergy.Plane
public import BeyondBox.StructuredEnergy.LineCS

/-!
# Surface geometry, transverse slices, and translation differences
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

abbrev Tri (K : Type*) [Field K] := Polynomial (Polynomial (Polynomial K))

def surface (F : Tri K) (x y z : K) : K := value (F.eval (C (C z))) x y

def TotalLe (F : Tri K) (d : ℕ) : Prop :=
  ∀ i ∈ F.support, (scale (F.coeff i)).natDegree + i ≤ d

/-- The exceptional family, with polynomial equality read on the whole
algebraic closure. -/
def Cylinder (f : K → K → K → K) : Prop :=
  ∃ (a b : K) (G : K[X][Y]), (a ≠ 0 ∨ b ≠ 0) ∧
    ∀ x y z, f x y z = value G (a*x+b*y) z

def lineX (s : Option K) (b t : K) := match s with
  | none => b
  | some _ => t

def lineY (s : Option K) (b t : K) := match s with
  | none => t
  | some a => a*t+b

def Contains (g : K → K → K) (ℓ : Option K × K) : Prop :=
  ∀ t, g (lineX ℓ.1 ℓ.2 t) (lineY ℓ.1 ℓ.2 t) = 0

def Parallel (f : K → K → K → K) (s : Option K) (T : Finset (K × K)) : Prop :=
  ∀ w ∈ T, Contains (fun x y => f x y w.1) (s,w.2)

/-- Factorization of a nonzero plane section over an algebraically closed
field, retaining the equations of its nonlinear components. -/
def Split (g : K → K → K) (d : ℕ) : Prop :=
  ∃ (G : Finset (K[X][Y])) (L : Finset (Option K × K)), G.card ≤ d ∧ L.card ≤ d ∧
    (∀ F ∈ G, Irreducible F ∧ Nonlinear F ∧ BoxDeg F d) ∧
    (∀ ℓ ∈ L, Contains g ℓ) ∧
    ∀ x y, g x y = 0 → (∃ F ∈ G, value F x y = 0) ∨ (∃ ℓ ∈ L, hits ℓ (x,y))

def AffinePair (g : K → K → K) : Prop :=
  ∃ a b c : K, ∀ u v, g u v = a*u + b*v + c

/-- No affine plane is contained in the surface. -/
def NoPlane (f : K → K → K → K) : Prop :=
  ∀ x y z : K → K → K, AffinePair x → AffinePair y → AffinePair z →
    (∀ u v r s, x u v = x r s → y u v = y r s → z u v = z r s → u = r ∧ v = s) →
    ∃ u v, f (x u v) (y u v) (z u v) ≠ 0

/-- The affine Bézout bound specialized to a surface and a nonzero
translation difference. The shift and the direction are independent. -/
def TranslationBezout (f : K → K → K → K) (d : ℕ) : Prop :=
  ∀ u v : K, (∃ x y z, f (x+u) (y+v) z ≠ f x y z) →
    ∀ s T, Parallel f s T →
      Parallel (fun x y z => f (x+u) (y+v) z - f x y z) s T → T.card ≤ d*(d-1)

/-- Classical inputs for an irreducible surface of degree between 2 and d. -/
structure SurfaceData (f : K → K → K → K) (d : ℕ) : Prop where
  cutZ : ∀ z, Split (fun x y => f x y z) d
  cutX : ∀ x, Split (fun y z => f x y z) d
  cutY : ∀ y, Split (fun x z => f x y z) d
  originX : ∃ G : K[X][Y], ∀ y z, f 0 y z = value G y z
  originY : ∃ G : K[X][Y], ∀ x z, f x 0 z = value G x z
  noPlane : NoPlane f
  bezout : TranslationBezout f d

def SurfaceClassics (K : Type*) [Field K] : Prop :=
  ∀ (F : Tri K) (d : ℕ), Irreducible F → ¬ TotalLe F 1 → TotalLe F d →
    SurfaceData (surface F) d

end BeyondBox.StructuredEnergy
