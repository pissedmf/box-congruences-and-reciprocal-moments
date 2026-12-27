module

public import BeyondBox.ExpansionReduction.Grid
public import Mathlib.Combinatorics.Nullstellensatz

/-!
# Detecting a polynomial in a single affine linear form
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

variable {ι K : Type*} [Field K]
variable {S : ι → Finset K} {F L : MvPolynomial ι K} {Q : K[X]} {d : ℕ}

/-- A univariate polynomial in one affine linear form, allowing a constant form. -/
def OneForm (F : MvPolynomial ι K) : Prop :=
  ∃ (Q : K[X]) (L : MvPolynomial ι K), L.totalDegree ≤ 1 ∧
    F = Q.eval₂ MvPolynomial.C L

lemma OneForm.map {E : Type*} [Field E] (h : OneForm F) (φ : K →+* E) :
    OneForm (MvPolynomial.map φ F) := by
  obtain ⟨Q,L,hl,rfl⟩ := h
  refine ⟨Q.map φ, MvPolynomial.map φ L, ?_, ?_⟩
  · unfold MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective L φ.injective]
    exact hl
  · rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
    have he : (MvPolynomial.map φ : MvPolynomial ι K →+* MvPolynomial ι E).comp
        MvPolynomial.C = MvPolynomial.C.comp φ := by ext; simp
    rw [he]

lemma form_degree (Q : K[X]) (hl : L.totalDegree ≤ 1) :
    (Q.eval₂ MvPolynomial.C L).totalDegree ≤ Q.natDegree := by
  rw [Polynomial.eval₂_eq_sum_range]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hl).trans
    ((Nat.mul_one _).trans_le (mem_range_succ_iff.mp hi)))

lemma form_value (Q : K[X]) (L : MvPolynomial ι K) (v : ι → K) :
    MvPolynomial.eval v (Q.eval₂ MvPolynomial.C L) = Q.eval (MvPolynomial.eval v L) := by
  rw [Polynomial.hom_eval₂]
  have he : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id K := by ext; simp
  rw [he]
  rfl

lemma one_form_on_grid [Finite ι] (hF : F.totalDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hL : L.totalDegree ≤ 1) (hs : ∀ i, d < (S i).card)
    (hv : ∀ v, InGrid S v → MvPolynomial.eval v F = Q.eval (MvPolynomial.eval v L)) :
    OneForm F := by
  refine ⟨Q,L,hL,sub_eq_zero.mp
    (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ S ?_ ?_)⟩
  · intro i
    exact (MvPolynomial.degreeOf_le_totalDegree _ i).trans_lt
      (((MvPolynomial.totalDegree_sub _ _).trans
        (max_le hF ((form_degree Q hL).trans hQ))).trans_lt (hs i))
  · intro x hx
    rw [map_sub, form_value, hv x hx, sub_self]

variable [Fintype ι]

def linearShift (a b : ι → K) (i : ι) : MvPolynomial ι K :=
  MvPolynomial.X i + ∑ j, MvPolynomial.C (a j) * (MvPolynomial.X j - MvPolynomial.C (b j))

lemma linearShift_degree (a b : ι → K) (i : ι) : (linearShift a b i).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)

lemma linearShift_value (a b x : ι → K) (i : ι) :
    MvPolynomial.eval x (linearShift a b i) = x i + ∑ j, a j * (x j - b j) := by
  simp [linearShift]

end BeyondBox.ExpansionReduction
