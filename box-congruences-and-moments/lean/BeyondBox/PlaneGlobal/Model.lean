module

public import BeyondBox.PlaneGlobal.Rank
public import BeyondBox.PlaneGlobal.Spread
public import BeyondBox.FibreFamily.Model

/-!
# Valued generic points and ordinary horizontal components
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

open scoped Polynomial

variable {k ι : Type} [Field k]

/-- An integral table over a valued extension, with a nonzero parameter
of positive value and trivial valuation on the base field. -/
structure Point (k ι : Type) [Field k] where
  K : Type
  [field : Field K]
  [coeff : Algebra k K]
  D : Scale K
  [residue : Algebra k D.Res]
  constants : D.Constants (algebraMap k K)
  compatible : constants.reduce = algebraMap k D.Res
  r : K
  v : ℝ
  value : D.Exact r v
  pos : 0 < v
  x : ι → D.ring

attribute [instance] Point.field Point.coeff Point.residue

namespace Point

variable (S : Point k ι)

def u := S.D.ring.subtype ∘ S.x

def red := S.D.red ∘ S.x

def raw (w : ι → ℕ) := down S.r w S.u

def dim [Finite ι] := coordinateRank k S.red

def solves (P : MvPolynomial ι k[X]) :=
  eval₂Hom (Polynomial.eval₂RingHom (algebraMap k S.K) S.r) S.u P = 0

theorem scaled (w : ι → ℕ) (P : MvPolynomial ι k) :
    S.solves (spread w P) ↔ aeval (S.raw w) P = 0 :=
  spread_iff _ S.value.nz w S.u P

end Point

/-- A generic point above a divisor on the horizontal closure. The
completion is the coefficient field A, while z is the Gauss variable.
The profile is the usual hypersurface degree bound. -/
structure Model (k ι : Type) [Field k] [Fintype ι] (d q : ℕ) extends Point k ι where
  A : Subfield K
  z : K
  gauss : GaussField D A z
  ground : ∀ a, algebraMap k K a ∈ A
  parameter : r ∈ A
  coordinate : ∀ i, toPoint.u i ∈ A
  normalized : v = 1/(q:ℝ)
  profile : Projection.profile k r D x toPoint.dim (d^(Fintype.card ι))
  density : DenseAt D A (Projection.table k r D x)

/-- A point of the generic fibre specializing to a given point lies
on a horizontal component. Take a divisor above a component of its
special fibre through the given point. The specialized tuple satisfies
the polynomial relations of its generic residue tuple. -/
def Components : Prop :=
  ∀ (k ι : Type) [Field k] [IsAlgClosed k] [Fintype ι] (d q : ℕ), 0 < d → 0 < q →
    ∀ (P : Set (MvPolynomial ι k[X])), (∀ f ∈ P, f.totalDegree ≤ d) →
      ∀ S : Point k ι, (∀ f ∈ P, S.solves f) →
        ∃ B : Model k ι d q, (∀ f ∈ P, B.solves f) ∧ Specializes k B.red S.red

end BeyondBox.PlaneGlobal
