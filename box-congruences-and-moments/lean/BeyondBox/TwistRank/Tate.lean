module

public import BeyondBox.TwistRank.Restriction
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Div

/-!
# Reducing the rational Tate-module isogeny factor
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.TwistRank

variable {R L K : Type*} [CommRing R] [Field L] [Field K]
  {r g : ℕ}

/-- The matrix on two-torsion in a basis consisting of a point and
its translate under a three-cycle. -/
theorem elliptic_three_cycle :
    Matrix.charpoly (!![0,-1;1,-1] : Matrix (Fin 2) (Fin 2) K) = X^2+X+1 := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp

/-- A flag adapted to complements and even subsets. No invariant choice
of splitting is required for either extension. -/
def flagged (J : Matrix (Fin (2*g)) (Fin (2*g)) K)
    (U : Matrix Unit (Fin (2*g) ⊕ Unit) K) (V : Matrix (Fin (2*g)) Unit K) :=
  Matrix.fromBlocks (1 : Matrix Unit Unit K) U 0
    (Matrix.fromBlocks J V 0 (1 : Matrix Unit Unit K))

theorem flagged_charpoly (J : Matrix (Fin (2*g)) (Fin (2*g)) K)
    (U : Matrix Unit (Fin (2*g) ⊕ Unit) K) (V : Matrix (Fin (2*g)) Unit K) :
    (flagged J U V).charpoly = J.charpoly*(X-1)^2 := by
  simp only [flagged, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_one,
    Fintype.card_unit, pow_one]
  ring

/-- The geometric inputs are over an integral coefficient ring R
with an embedding into L and a separate reduction map into K. In the
application these are the 2-adic integers, the 2-adic numbers and the
algebraic closure of the field of two elements, respectively. -/
structure TateAction (R L K : Type*) [CommRing R] [Field L] [Field K] (r g : ℕ) where
  incl : R →+* L
  inj : Function.Injective incl
  reduce : R →+* K
  E : Matrix (Fin 2) (Fin 2) R
  J : Matrix (Fin (2*g)) (Fin (2*g)) R
  three : E.map reduce = !![0,-1;1,-1]
  quotient : (E.map incl).charpoly^r ∣ (J.map incl).charpoly
  cycles : Finset ℕ
  length : ℕ → ℕ
  pos : ∀ i ∈ cycles, 0 < length i
  size : ∑ i ∈ cycles, length i = 2*g + 2
  U : Matrix Unit (Fin (2*g) ⊕ Unit) K
  V : Matrix (Fin (2*g)) Unit K
  permutation : (flagged (J.map reduce) U V).charpoly = ∏ i ∈ cycles, (X ^ length i - 1)

namespace TateAction
variable (D : TateAction R L K r g)

theorem reduced : (X^2+X+1 : K[X])^r ∣ (D.J.map D.reduce).charpoly := by
  have h := D.quotient
  rw [Matrix.charpoly_map, Matrix.charpoly_map, ← Polynomial.map_pow] at h
  have hi := (Polynomial.map_dvd_map D.incl D.inj (D.E.charpoly_monic.pow r)).mp h
  obtain ⟨q,hq⟩ := hi
  refine ⟨q.map D.reduce, ?_⟩
  rw [Matrix.charpoly_map,hq,Polynomial.map_mul,Polynomial.map_pow,
    ← Matrix.charpoly_map,D.three,elliptic_three_cycle]

def data : BranchData K r g where
  cycles := D.cycles
  length := D.length
  pos := D.pos
  size := D.size
  jacobian := (D.J.map D.reduce).charpoly
  even_subsets := (flagged_charpoly _ _ _).symm.trans D.permutation
  tate := D.reduced

include D in
theorem bound [IsAlgClosed K] [CharP K 2] : 3*r ≤ 2*g + 2 :=
  D.data.restriction

end TateAction
end BeyondBox.TwistRank
