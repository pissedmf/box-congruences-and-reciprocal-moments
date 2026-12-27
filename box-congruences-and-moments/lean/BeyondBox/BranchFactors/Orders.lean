module

public import BeyondBox.BranchFactors.Angle
public import BeyondBox.BranchFactors.Tame
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Simple real branch factors have the claimed local orders
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter
open scoped Classical

namespace BeyondBox.BranchFactors

variable {ι : Type*} [Fintype ι] {m B a : ℕ}

structure Separated (P : ι → Polynomial ℝ) : Prop where
  simple : ∀ i x, (P i).eval x = 0 → (P i).derivative.eval x ≠ 0
  disjoint : ∀ i x, (P i).eval x = 0 → ∀ j, j ≠ i → (P j).eval x ≠ 0

def profile (P : ι → Polynomial ℝ) (e : ι → ℕ) (x : ℝ) :=
  ∏ i, (P i).eval x ^ e i

theorem profile_continuous (P : ι → Polynomial ℝ) (e : ι → ℕ) :
    Continuous (profile P e) :=
  continuous_finsetProd _ (fun i _ => (P i).continuous.pow _)

theorem Separated.order {P : ι → Polynomial ℝ} (hP : Separated P)
    (e : ι → ℕ) (ha : ∀ i, e i ≤ a) : OrderBound (profile P e) a := by
  intro x
  by_cases hx : ∃ i, (P i).eval x = 0
  · obtain ⟨i,hi⟩ := hx
    obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show IsRoot (P i) x from hi)
    have hq : Q.eval x ≠ 0 := by
      have h := hP.simple i x hi
      simpa [hQ,derivative_mul] using h
    let R : ι → Polynomial ℝ := fun j => if j = i then Q else P j
    have hr : ∀ j, (R j).eval x ≠ 0 := by
      intro j
      by_cases hj : j = i
      · simpa [R,hj] using hq
      · simpa [R,hj] using hP.disjoint i x hi j hj
    refine ⟨e i,profile R e,ha i,(profile_continuous R e).continuousAt,
      prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hr j),Eventually.of_forall ?_⟩
    intro y
    unfold profile
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ
      (fun j => (R j).eval y ^ e j) (mem_univ i)]
    have hu : (∏ j ∈ univ.erase i, (R j).eval y ^ e j) =
        ∏ j ∈ univ.erase i, (P j).eval y ^ e j :=
      prod_congr rfl (fun j hj => by simp [R,(mem_erase.mp hj).1])
    rw [hu,hQ,eval_mul,eval_sub,eval_X,eval_C,mul_pow,mul_assoc]
    simp [R]
  · have hno : ∀ j, (P j).eval x ≠ 0 := fun j hj => hx ⟨j,hj⟩
    refine ⟨0,profile P e,Nat.zero_le _,(profile_continuous P e).continuousAt,
      prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hno j),Eventually.of_forall ?_⟩
    intro y
    simp

namespace BranchData

variable (A : BranchData ι m B)

def maxIndex := univ.sup fun i => (A.cycle i).index

theorem le_maxIndex (i : ι) : (A.cycle i).index ≤ A.maxIndex :=
  le_sup (f := fun i => (A.cycle i).index) (mem_univ i)

theorem maxIndex_bounds : 0 < A.maxIndex ∧ 2*A.maxIndex < B := by
  have hd : (univ : Finset ι).Nonempty := by
    by_contra! h
    have hr := A.three_le
    simp [r,h] at hr
  obtain ⟨i,_,h⟩ := exists_mem_eq_sup univ hd (fun i => (A.cycle i).index)
  rw [maxIndex,h]
  exact ⟨(A.cycle i).index_pos,A.twice_index_lt i⟩

theorem order_bound {P : ι → Polynomial ℝ} (hp : Separated P) :
    OrderBound (profile P (fun i => (A.cycle i).index)) A.maxIndex :=
  hp.order _ A.le_maxIndex

end BranchData

end BeyondBox.BranchFactors
