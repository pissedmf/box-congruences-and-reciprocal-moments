module

public import BeyondBox.CubicSurface.Primitive
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.DualNumber

/-!
# Plane covers by independent univariate equations and their regular maps
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicSurface

open MvPolynomial

/-- Arbitrary cubic equations with a scalar leading coefficient. The open
condition depends on the base. Each slot may contribute two rational
functions on its root cover. -/
structure Rule (k : Type) [CommRing k] where
  a : Poly k 2
  b : Poly k 2
  c : Poly k 2
  lead : k
  test : Poly k 2
  left : Poly k 3
  right : Poly k 3
  den : Poly k 3

namespace Rule

variable {k K : Type} [CommRing k] [CommRing K]

def size (f : Rule k) :=
  f.a.totalDegree + f.b.totalDegree + f.c.totalDegree + f.test.totalDegree +
    f.left.totalDegree + f.right.totalDegree + f.den.totalDegree

def map (f : Rule k) (ι : k →+* K) : Rule K :=
  ⟨f.a.map ι,f.b.map ι,f.c.map ι,ι f.lead,f.test.map ι,
    f.left.map ι,f.right.map ι,f.den.map ι⟩

theorem size_map (f : Rule k) (ι : k →+* K) : (f.map ι).size ≤ f.size := by
  have h (n : ℕ) (P : Poly k n) : (P.map ι).totalDegree ≤ P.totalDegree :=
    Finset.sup_mono (support_map_subset _ _)
  unfold size map
  repeat' first | exact h _ _ | apply Nat.add_le_add

variable (f : Rule k) (ι : k →+* K) (d u v : K)

def cubic : K :=
  eval₂Hom ι ![d,u] f.a + eval₂Hom ι ![d,u] f.b * v +
    eval₂Hom ι ![d,u] f.c * v ^ 2 + ι f.lead * v ^ 3

def deriv : K :=
  eval₂Hom ι ![d,u] f.b + 2 * eval₂Hom ι ![d,u] f.c * v + 3 * ι f.lead * v ^ 2

def gate := eval₂Hom ι ![d,u] f.test
def divisor := eval₂Hom ι ![d,u,v] f.den

def pair [Inv K] : K × K :=
  (eval₂Hom ι ![d,u,v] f.left * (f.divisor ι d u v)⁻¹,
   eval₂Hom ι ![d,u,v] f.right * (f.divisor ι d u v)⁻¹)

end Rule

abbrev Base (n : ℕ) (K : Type) := Fin (n+2) → K

def point {K : Type} {n : ℕ} (d u : K) (v : Fin n → K) : Base n K :=
  Fin.cons d (Fin.cons u v)

structure Chart (k : Type) [Field k] (n : ℕ) where
  f : Fin n → Rule k
  shift : Fin n → k × k
  negative : Fin n → Bool

namespace Chart

variable {k K : Type} [Field k] [CommRing K] {n : ℕ}
    (C : Chart k n) (ι : k →+* K) (x : Base n K) (i : Fin n)

def d := x 0 + ι (C.shift i).1
def u := x 1 + ι (C.shift i).2

def roots : Prop := ∀ j : Fin n,
  (C.f j).cubic ι (C.d ι x j) (C.u ι x j) (x j.succ.succ) = 0

def locus : Set (Base n K) := {y | C.roots ι y ∧ ∀ j : Fin n,
  (C.f j).gate ι (C.d ι y j) (C.u ι y j) ≠ 0 ∧
  (C.f j).divisor ι (C.d ι y j) (C.u ι y j) (y j.succ.succ) ≠ 0}

def smooth : Prop :=
  ∀ j : Fin n, (C.f j).lead ≠ 0 ∧ ∀ a b : K, (C.f j).gate ι a b ≠ 0 →
    ∀ v : K, (C.f j).cubic ι a b v = 0 → (C.f j).deriv ι a b v ≠ 0

def output [Inv K] : K × K :=
  ∑ j : Fin n,
    let w := (C.f j).pair ι (C.d ι x j) (C.u ι x j) (x j.succ.succ)
    if C.negative j then -w else w

def target [Inv K] : Fin 2 → K := ![(C.output ι x).1,(C.output ι x).2]

def graph [Inv K] : Fin 2 ⊕ Fin (n+2) → K := Sum.elim (C.target ι x) x

def irreducible [Inv K] : Prop :=
  ∀ P Q : MvPolynomial (Fin 2 ⊕ Fin (n+2)) k,
    (∀ y ∈ C.locus ι, eval₂Hom ι (C.graph ι y) P * eval₂Hom ι (C.graph ι y) Q = 0) →
    (∀ y ∈ C.locus ι, eval₂Hom ι (C.graph ι y) P = 0) ∨
    (∀ y ∈ C.locus ι, eval₂Hom ι (C.graph ι y) Q = 0)

end Chart

end BeyondBox.CubicSurface
