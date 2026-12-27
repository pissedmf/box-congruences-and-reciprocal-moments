module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Degree and coefficient bounds for polynomial substitutions
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {σ τ : Type*} {M d e : ℕ} {f g : MvPolynomial σ ℤ}

/-- A depth certificate for a sum of monomials. The same budget pays for
the degree and for a power of M bounding the absolute coefficients. -/
inductive Cost (M : ℕ) : ℕ → MvPolynomial σ ℤ → Prop
  | const {d : ℕ} {a : ℤ} (ha : a.natAbs ≤ M^d) : Cost M d (C a)
  | add {d : ℕ} {f g : MvPolynomial σ ℤ} (hf : Cost M d f) (hg : Cost M d g) :
      Cost M (d+1) (f + g)
  | var {d : ℕ} {f : MvPolynomial σ ℤ} (hf : Cost M d f) (j : σ) :
      Cost M (d+1) (f * X j)

namespace Cost

theorem zero : Cost M d (0 : MvPolynomial σ ℤ) := by
  simpa using (const (σ := σ) (M := M) (d := d) (a := 0) (by simp))

theorem one : Cost M 0 (1 : MvPolynomial σ ℤ) := by
  simpa using (const (σ := σ) (M := M) (d := 0) (a := 1) (by simp))

theorem variable_cost (j : σ) : Cost M 1 (X j) := by
  simpa using (one (σ := σ) (M := M)).var j

theorem mono (hf : Cost M d f) (h : d ≤ e) : Cost M e f := by
  induction h with
  | refl => exact hf
  | step _ ih => simpa using ih.add zero

theorem scale (hf : Cost M d f) {a : ℤ} (ha : a.natAbs ≤ M^e) :
    Cost M (e+d) (C a * f) := by
  induction hf with
  | const hb =>
    rw [← map_mul]
    exact const (by rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul ha hb)
  | add _ _ ih ik =>
    rw [mul_add,← Nat.add_assoc]
    exact ih.add ik
  | var _ j ih =>
    rw [← mul_assoc,← Nat.add_assoc]
    exact ih.var j

theorem mul (hf : Cost M d f) (hg : Cost M e g) : Cost M (d+e) (f*g) := by
  induction hf with
  | const ha => exact hg.scale ha
  | add _ _ ih ik =>
    rw [add_mul,Nat.add_right_comm]
    exact ih.add ik
  | var _ j ih =>
    rw [mul_right_comm,Nat.add_right_comm]
    exact ih.var j

theorem sub (hf : Cost M d f) (hg : Cost M d g) : Cost M (d+1) (f-g) := by
  have hh := hg.scale (a := -1) (e := 0) (by simp)
  rw [sub_eq_add_neg]
  exact hf.add (by simpa using hh)

theorem sum {I : Type*} (s : Finset I) (P : I → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Cost M d (P i)) : Cost M (d+s.card) (∑ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,← Nat.add_assoc]
    exact ((h i (mem_insert_self _ _)).mono (Nat.le_add_right _ _)).add
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {I : Type*} (s : Finset I) (P : I → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Cost M d (P i)) : Cost M (d*s.card) (∏ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,card_empty,mul_zero]; exact one
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.mul_succ,add_comm]
    exact (h i (mem_insert_self _ _)).mul
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem degree (hf : Cost M d f) : f.totalDegree ≤ d := by
  induction hf with
  | const _ => rw [totalDegree_C]; exact Nat.zero_le _
  | add _ _ ih ik =>
    exact (totalDegree_add _ _).trans (max_le ih ik |>.trans (Nat.le_succ _))
  | var _ j ih => exact (totalDegree_mul _ _).trans (Nat.add_le_add ih (by simp))

theorem coeff_le (hM : 2 ≤ M) (hf : Cost M d f) (m : σ →₀ ℕ) :
    (f.coeff m).natAbs ≤ M^d := by
  induction hf generalizing m with
  | const ha =>
    rw [coeff_C]
    split <;> simp_all
  | @add d p q _ _ ih ik =>
    change (p.coeff m + q.coeff m).natAbs ≤ _
    rw [pow_succ]
    exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (ih m) (ik m)).trans
      (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hM))
  | var _ j ih =>
    rw [coeff_mul_X']
    split
    · exact (ih _).trans (pow_le_pow_right₀ (by omega) (Nat.le_succ _))
    · simp

end Cost

/-- The substitution budget for a fixed polynomial depends on the variable
budget but is independent of the integer values in the substitution. -/
theorem subst_cost (σ : Type*) (d : ℕ) (f : MvPolynomial τ ℤ) :
    ∃ e : ℕ, ∀ M : ℕ, 2 ≤ M → ∀ Xs : τ → MvPolynomial σ ℤ,
      (∀ i, Cost M d (Xs i)) → Cost M e (eval₂Hom C Xs f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs,fun M hm x _ => ?_⟩
    rw [eval₂Hom_C]
    exact Cost.const (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm _))
  | add f g hf hg =>
    obtain ⟨j,hj⟩ := hf
    obtain ⟨k,hk⟩ := hg
    refine ⟨max j k + 1,fun M hm x hx => ?_⟩
    rw [map_add]
    exact ((hj M hm x hx).mono (le_max_left _ _)).add ((hk M hm x hx).mono (le_max_right _ _))
  | mul_X f i hf =>
    obtain ⟨j,hj⟩ := hf
    refine ⟨j+d,fun M hm x hx => ?_⟩
    rw [map_mul,eval₂Hom_X']
    exact (hj M hm x hx).mul (hx i)

abbrev Form (σ : Type*) := MvPolynomial σ ℤ

def evaluate {σ A : Type*} [CommRing A] (x : σ → A) : Form σ →+* A :=
  eval₂Hom (Int.castRingHom A) x

def locus {σ : Type*} (P : Finset (Form σ)) (A : Type*) [CommRing A] : Set (σ → A) :=
  {x | ∀ f ∈ P, evaluate x f = 0}

end BeyondBox.ArithmeticChart
