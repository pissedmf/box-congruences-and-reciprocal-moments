module

public import BeyondBox.ArithmeticChart.Pseudo
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Successive coordinate elimination of integral forms
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {σ τ F : Type*} [CommRing F] {m M d : ℕ}

theorem Cost.rename {P : Form σ} (h : Cost M d P) (e : σ → τ) :
    Cost M d (MvPolynomial.rename e P) := by
  induction h with
  | const ha => rw [MvPolynomial.rename_C]; exact .const ha
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | var _ j ih => rw [map_mul,MvPolynomial.rename_X]; exact ih.var _

theorem Cost.pow {P : Form σ} (h : Cost M d P) (r : ℕ) : Cost M (d*r) (P^r) := by
  induction r with
  | zero => rw [mul_zero,pow_zero]; exact .one
  | succ r ih => rw [Nat.mul_succ,pow_succ]; exact ih.mul h

def dropFirst (P : Form (Fin (m+1))) := MvPolynomial.finSuccEquiv ℤ m P

abbrev OneVar (σ : Type*) := (Form σ)[X]

def fibre (x : σ → F) (P : OneVar σ) := P.map (evaluate x)

theorem fibre_coeff (x : σ → F) (P : OneVar σ) (i : ℕ) :
    (fibre x P).coeff i = evaluate x (P.coeff i) := coeff_map _ _

theorem fibre_result (x : Fin m → F) (z : F) (f : Form (Fin (m+1))) :
    (fibre x (dropFirst f)).eval z = evaluate (Fin.cons z x) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [fibre,dropFirst,MvPolynomial.finSuccEquiv_apply,MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply,map_C,eval_C,evaluate]
  | add f g ih ik =>
    simp only [fibre,dropFirst,map_add,Polynomial.map_add,eval_add] at ih ik ⊢
    rw [ih,ik]
  | mul_X f j ih =>
    simp only [fibre,dropFirst,map_mul,Polynomial.map_mul,eval_mul] at ih ⊢
    rw [ih]
    congr 1
    cases j using Fin.cases with
    | zero =>
      rw [MvPolynomial.finSuccEquiv_X_zero,map_X,eval_X,evaluate,MvPolynomial.eval₂Hom_X']
      rfl
    | succ i =>
      rw [MvPolynomial.finSuccEquiv_X_succ,map_C,eval_C,evaluate,evaluate,
        MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X',Fin.cons_succ]

theorem Cost.fibre_degree {P : Form (Fin (m+1))} (hc : Cost M d P) (x : Fin m → F) :
    (fibre x (dropFirst P)).natDegree ≤ d := by
  apply natDegree_map_le.trans
  rw [dropFirst,MvPolynomial.natDegree_finSuccEquiv]
  exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans hc.degree

theorem Cost.dropped {P : Form (Fin (m+1))} (hc : Cost M d P) : Short M d (dropFirst P) := by
  intro i
  unfold dropFirst
  induction hc generalizing i with
  | const ha =>
    rw [MvPolynomial.finSuccEquiv_apply,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,coeff_C]
    split
    · exact .const ha
    · exact .zero
  | add _ _ ih ik =>
    rw [map_add,coeff_add]
    exact (ih i).add (ik i)
  | var _ j ih =>
    rw [map_mul]
    cases j using Fin.cases with
    | zero =>
      rw [MvPolynomial.finSuccEquiv_X_zero]
      cases i with
      | zero => rw [coeff_mul_X_zero]; exact .zero
      | succ k => rw [coeff_mul_X]; exact (ih k).mono (Nat.le_succ _)
    | succ l =>
      rw [MvPolynomial.finSuccEquiv_X_succ,coeff_mul_C]
      exact (ih i).var l

theorem fibre_degree_eq (P : OneVar σ) (x : σ → F) (hr : evaluate x (P.coeff d) ≠ 0)
    (hh : ∀ i, d < i → evaluate x (P.coeff i) = 0) : (fibre x P).natDegree = d := by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => (fibre_coeff x P i).trans (hh i hi)
  · by_contra! hl
    exact hr ((fibre_coeff x P d).symm.trans (coeff_eq_zero_of_natDegree_lt hl))

theorem fibre_reduce (x : σ → F) (H Q : OneVar σ) (r k : ℕ) :
    fibre x (reduceBy H Q r k) = reduceBy (fibre x H) (fibre x Q) r k := map_reduce _ _ _ _ _

end BeyondBox.ArithmeticChart
