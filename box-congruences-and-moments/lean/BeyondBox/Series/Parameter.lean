module

public import BeyondBox.Series.Minimum

/-!
# Rational inverse at a smooth point of a polynomial curve
-/

@[expose] public section

noncomputable section

open Finset PowerSeries BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Series

variable {F : Type*} [Field F] {D : Scale F} {x y B : F⟦X⟧} {a b c q r : ℝ}

theorem Bdd.add (hx : Bdd D x) (hy : Bdd D y) : Bdd D (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨min a b,D.series.add (ha.lower (min_le_left _ _)) (hb.lower (min_le_right _ _))⟩

theorem Bdd.eval {ι : Type*} (hD : RealOrders D) {z : ι → F⟦X⟧}
    (hz : ∀ i, Bdd D (z i)) (P : MvPolynomial ι F) : Bdd D (MvPolynomial.aeval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    exact hD.constant a
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i h =>
    rw [map_mul,MvPolynomial.aeval_X]
    exact h.mul (hz _)

structure Parameter (u : Fin 2 → Polynomial F) (x : F⟦X⟧) where
  zero : constantCoeff x = 0
  one : coeff 1 x = 1
  A : MvPolynomial (Fin 2) F
  B : MvPolynomial (Fin 2) F
  regular : constantCoeff (MvPolynomial.aeval (fun j => Polynomial.aeval x (u j)) B) ≠ 0
  ratio : MvPolynomial.aeval (fun j => Polynomial.aeval x (u j)) B * x =
    MvPolynomial.aeval (fun j => Polynomial.aeval x (u j)) A
  active : ∃ i, (u i).natDegree ≠ 0

variable {u : Fin 2 → Polynomial F}

theorem Parameter.bdd (p : Parameter u x) (hD : RealOrders D)
    (h : ∀ i, Bdd D (Polynomial.aeval x (u i))) : Bdd D x := by
  obtain ⟨i,hi⟩ := p.active
  exact polynomial hD (Bdd.eval hD h p.B) (p.ratio.symm ▸ Bdd.eval hD h p.A)
    p.regular (Nat.pos_of_ne_zero hi) (h _)

theorem Parameter.transfer [IsAlgClosed F] (p : Parameter u x) (hD : RealOrders D)
    (h : ∀ i, Bdd D (Polynomial.aeval x (u i))) {P : Polynomial F}
    (he : High D (Polynomial.aeval x P) q) (n : ℕ) :
    D.high (P.coeff n) q :=
  Series.transfer hD (p.bdd hD h) p.zero p.one he n

theorem composed {ι : Type*} (u : ι → Polynomial F) (x : F⟦X⟧) (P : MvPolynomial ι F) :
    Polynomial.aeval x (MvPolynomial.aeval u P) =
    MvPolynomial.aeval (fun i => Polynomial.aeval x (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C]; exact Polynomial.aeval_C _ _
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i h => rw [map_mul,map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X,h]

end BeyondBox.Series
