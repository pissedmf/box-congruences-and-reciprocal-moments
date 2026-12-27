module

public import BeyondBox.CubicSurface.Chart
public import BeyondBox.CubicSurface.Exceptional
public import BeyondBox.CubicFourier.Covers

/-!
# Classical geometric inputs for arbitrary cubic covers of a plane
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicSurface

open Polynomial

variable {k Ω : Type} [Field k] [Field Ω] {n : ℕ}

namespace Chart

variable (C : Chart k n) (ι : k →+* Ω)

section Generic

variable (E K L : Type) [Field E] [Field K] [Field L]
    [Algebra Ω[X] E] [Algebra E[X] K] [Algebra K L]

def constants : k →+* E :=
  (algebraMap Ω[X] E).comp (Polynomial.C.comp ι)

def push : E →+* L :=
  (algebraMap K L).comp ((algebraMap E[X] K).comp Polynomial.C)

def generic (i : Fin n) (v : L) :=
  let η := constants ι E
  let φ := push E K L
  (C.f i).cubic (φ.comp η)
    (φ (algebraMap Ω[X] E X + η (C.shift i).1))
    (algebraMap K L (algebraMap E[X] K X) + φ (η (C.shift i).2)) v

end Generic

/-- The simultaneous root tuples form one orbit over the rational
function field in two independent variables. -/
def transitive : Prop :=
  ∀ (E K L : Type) [Field E] [Field K] [Field L]
    [Algebra Ω[X] E] [IsFractionRing Ω[X] E]
    [Algebra E[X] K] [IsFractionRing E[X] K]
    [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (x : Fin n → Fin 3 → L), (∀ i, Function.Injective (x i)) →
    (∀ i z, C.generic ι E K L i z = 0 ↔ ∃ j, z = x i j) →
    ∀ a b : Fin n → Fin 3, ∃ g : Gal(L/K), ∀ i, g (x i (a i)) = x i (b i)

def infinitesimal : k →+* DualNumber Ω := (TrivSqZeroExt.inlHom Ω Ω).comp ι

/-- Two tangent vectors at a single point with independent images. -/
def fullRank : Prop :=
  ∃ x ∈ C.locus ι, ∃ a b : Base n (DualNumber Ω),
    (∀ i, (a i).fst = x i) ∧ (∀ i, (b i).fst = x i) ∧
    C.roots (infinitesimal ι) a ∧ C.roots (infinitesimal ι) b ∧
    let u := C.output (infinitesimal ι) a
    let v := C.output (infinitesimal ι) b
    u.1.snd * v.2.snd - u.2.snd * v.1.snd ≠ 0

/-- All three-coordinate projections of the graph have bounded-degree
equations. We allow repetitions of coordinates. -/
def projected (B : ℕ) : Prop :=
  ∀ m l : ℕ, m + l = 3 → ∀ (i : Fin m → Fin 2) (j : Fin l → Fin (n+2)),
    ∃ P, Relation ι (C.locus ι) (fun x => C.target ι x ∘ i) (fun x => x ∘ j) B B P

end Chart

/-- General inputs only. A chart can have any number of slots, any cubic
coefficients polynomial in the base coordinates, any principal open test
and any pair of sums of rational functions regular there. -/
structure Standard : Prop where
  /-- Transitive geometric monodromy of a finite étale cover gives
  irreducibility, preserved by restriction and the graph embedding. -/
  orbit : ∀ {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] {n : ℕ}
    (C : Chart k n) (ι : k →+* Ω), C.smooth ι → (C.locus ι).Nonempty →
    C.transitive ι → C.irreducible ι
  /-- Full differential rank at a smooth point implies dominance. -/
  jacobian : ∀ {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] {n : ℕ}
    (C : Chart k n) (ι : k →+* Ω), C.smooth ι → C.fullRank ι →
    Dominant ι (C.locus ι) (fun x => C.target ι x)
  /-- Degree bound for linear projections after clearing denominators.
  A finite cover of a plane has dimension at most two. -/
  projection : ∀ n D : ℕ, ∃ B : ℕ, ∀ {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω]
    (C : Chart k n) (ι : k →+* Ω), (∀ i, (C.f i).size ≤ D) →
    (∀ i, (C.f i).lead ≠ 0) → C.projected ι B
  bezout : PlaneBezout

end BeyondBox.CubicSurface
