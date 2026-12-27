module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# The degree-six specialization polynomial and its exact discriminant
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.NewPoints.Sextic

variable {K : Type} [Field K] {f g : K[X]}

/-- Padding the second degree in the resultant has no effect for monic f. -/
private lemma pad (hf : f.Monic) {n : ℕ} (h : g.natDegree ≤ n) :
    resultant f g f.natDegree n = resultant f g := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl]
  simp [hf.leadingCoeff]

private lemma res_mul (hf : f.Monic) (g h : K[X]) :
    resultant f (g*h) = resultant f g * resultant f h := by
  rw [← pad hf (natDegree_mul_le (p := g) (q := h)), resultant_mul_right _ _ _ _ le_rfl]

private lemma res_add (hf : f.Monic) (g p : K[X]) :
    resultant f (g + f*p) = resultant f g := by
  let n := (g+f*p).natDegree + g.natDegree + p.natDegree + f.natDegree
  have h₁ : (g+f*p).natDegree ≤ n := by unfold n; omega
  have h₂ : p.natDegree + f.natDegree ≤ n := by unfold n; omega
  have h₃ : g.natDegree ≤ n := by unfold n; omega
  rw [← pad hf h₁, resultant_add_mul_right _ _ _ _ _ h₂ le_rfl, pad hf h₃]

def q : K[X] := X^2 + X

def F (t : K) : K[X] := (q+1)^3 + C (1-t^2) * q^2

theorem quadratic (a : K) :
    (q-C a).Monic ∧ (q-C a).natDegree = 2 := by
  have hl : (X-C a).natDegree < (X^2 : K[X]).natDegree := by
    rw [natDegree_X_sub_C,natDegree_X_pow]
    decide
  rw [q, add_sub_assoc]
  exact ⟨(monic_X_pow _).add_of_left (degree_lt_degree hl),
    (natDegree_add_eq_left_of_natDegree_lt hl).trans (natDegree_X_pow _)⟩

theorem data (t : K) : (F t).Monic ∧ (F t).natDegree = 6 := by
  have hq : (q : K[X]).natDegree = 2 := by simpa using (quadratic (0:K)).2
  have h₁ : (q+1 : K[X]).Monic := by simpa using (quadratic (-1:K)).1
  have h₂ : (q+1 : K[X]).natDegree = 2 := by simpa using (quadratic (-1:K)).2
  have hdeg : ((q+1)^3 : K[X]).natDegree = 6 := by rw [natDegree_pow,h₂]
  have hl : (C (1-t^2) * q^2).natDegree < ((q+1)^3 : K[X]).natDegree := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_C,natDegree_pow,hq,hdeg]
    decide
  exact ⟨(h₁.pow 3).add_of_left (degree_lt_degree hl),
    (natDegree_add_eq_left_of_natDegree_lt hl).trans hdeg⟩

theorem res_quadratic (t a : K) :
    resultant (F t) (q-C a) = ((a+1)^3 + (1-t^2)*a^2)^2 := by
  let z : K[X] := (q+1)^2 + (q+1)*(C a+1) + (C a+1)^2 + C (1-t^2)*(q+C a)
  have he : F t = C ((a+1)^3 + (1-t^2)*a^2) + (q-C a)*z := by
    unfold F z
    simp only [map_add,map_sub,map_one,map_mul,map_pow]
    ring
  obtain ⟨hm,hd⟩ := quadratic a
  have hf := (data t).2
  rw [resultant_comm]
  conv_lhs => lhs; rw [hd,hf]
  rw [show (-1:K) ^ (6*2 : ℕ) = 1 by norm_num, one_mul]
  rw [he,res_add hm, resultant_C_right, natDegree_C, hd]
  simp

private lemma ctwo : C (2 : K) = 2 := by
  rw [show (2:K) = 1+1 by ring, map_add, map_one]
  ring

private lemma cthree : C (3 : K) = 3 := by
  rw [show (3:K) = 2+1 by ring, map_add, map_one, ctwo]
  ring

theorem critical_identity (t : K) :
    q * (F t).derivative =
      ((2*X+1)*(q+1)^2)*(q-2) + F t * (2*(2*X+1)) := by
  unfold F q
  simp only [derivative_add,derivative_mul,derivative_C,derivative_one,derivative_X,
    derivative_pow]
  norm_num
  simp only [ctwo, cthree]
  ring

variable [CharZero K]

theorem res_linear (t : K) : resultant (F t) (2*X+1) = 31-4*t^2 := by
  have hl : (2*X+1 : K[X]) = C (2:K) * (X - C (-1/2:K)) := by
    rw [mul_sub, ← map_mul, show (2:K)*(-1/2) = -1 by norm_num]
    simp [ctwo]
  have hd : (2*X+1 : K[X]).natDegree = 1 := by
    rw [hl, natDegree_C_mul (by norm_num : (2:K) ≠ 0), natDegree_X_sub_C]
  change resultant (F t) (2*X+1) _ (2*X+1 : K[X]).natDegree = _
  rw [hd,hl,resultant_C_mul_right,resultant_X_sub_C_right _ _ _ le_rfl, (data t).2]
  simp only [F,q,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_one]
  ring

theorem res_derivative (t : K) :
    resultant (F t) (F t).derivative = (1-t^2)^4*(31-4*t^2)^3 := by
  have hm := (data t).1
  have h₀ : resultant (F t) q = 1 := by
    have e := res_quadratic t 0
    rw [show q-C (0:K) = q by simp] at e
    simpa using e
  have h₁ : resultant (F t) (q+1) = (1-t^2)^2 := by
    have e := res_quadratic t (-1)
    rw [show q-C (-1:K) = q+1 by simp] at e
    simpa using e
  have h₂ : resultant (F t) (q-2) = (31-4*t^2)^2 := by
    have e := res_quadratic t 2
    rw [ctwo,show ((2:K)+1)^3 + (1-t^2)*2^2 = 31-4*t^2 by ring] at e
    simpa using e
  calc
    _ = resultant (F t) (q * (F t).derivative) := by rw [res_mul hm,h₀,one_mul]
    _ = _ := by
      rw [critical_identity,res_add hm,res_mul hm,res_mul hm,res_linear,h₂,
        pow_two (q+1),res_mul hm,h₁]
      ring

/-- The discriminant of the fibre sextic gives exactly the degree-fourteen
branch polynomial, without an unspecified proportionality factor. -/
theorem discr_fibre (t : K) :
    (F t).discr = (t^2-1)^4*(4*t^2-31)^3 := by
  obtain ⟨hm,hd⟩ := data t
  have hpos : 0 < (F t).degree := natDegree_pos_iff_degree_pos.mp (by rw [hd]; decide)
  have he := resultant_deriv hpos
  rw [pad hm (natDegree_derivative_le _), res_derivative, hm.leadingCoeff, hd] at he
  norm_num at he
  linear_combination he

/-- The original model is the fibre sextic at zero and has six simple
roots over an algebraic closure in characteristic zero. -/
theorem separable : (F (0:K)).Separable := by
  apply (isUnit_resultant_iff_isCoprime (data (0:K)).1).mp
  rw [res_derivative]
  norm_num

end BeyondBox.NewPoints.Sextic
