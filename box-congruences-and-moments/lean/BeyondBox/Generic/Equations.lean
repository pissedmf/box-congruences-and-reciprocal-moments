module

public import BeyondBox.Generic.Products
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight

/-!
# Specializing finite systems of polynomial identities

Every finite family of identities true in the quotient is already
true simultaneously at one site. The identities can be of different
degrees.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Generic

variable {I J ι : Type*} {F : I → Type*} [∀ i, Field (F i)] {L : Type*} [Field L]
  {d : ℕ}

theorem common [Fintype J] (q : (∀ i, F i) →+* L)
    (P : J → Polynomial (∀ i, F i)) (h : ∀ j, (P j).map q = 0) :
    ∃ i, ∀ j, (P j).map (proj F i) = 0 := by
  let T := Σ j, ↥(P j).support
  let v : T → ∀ i, F i := fun z => (P z.1).coeff z.2.val
  have he : ∃ i, ∀ z, v z i = 0 := by
    by_contra! hu
    obtain ⟨⟨j,n⟩,hj⟩ := one_survives q v hu
    apply hj
    change q ((P j).coeff n.val) = 0
    rw [← coeff_map,h,coeff_zero]
  obtain ⟨i,hi⟩ := he
  refine ⟨i,fun j => ?_⟩
  ext n
  rw [coeff_map,coeff_zero]
  by_cases hn : n ∈ (P j).support
  · exact hi ⟨j,⟨n,hn⟩⟩
  rw [notMem_support_iff.mp hn,map_zero]

theorem preimage (q : (∀ i, F i) →+* L) (hq : Function.Surjective q)
    (P : L[X]) (hd : P.natDegree ≤ d) :
    ∃ Q : Polynomial (∀ i, F i), Q.natDegree ≤ d ∧ Q.map q = P := by
  have : Nontrivial (∀ i, F i) := ⟨⟨0,1,fun h => zero_ne_one (α := L) (by simpa using congrArg q h)⟩⟩
  choose c hc using hq
  let Q := ∑ n ∈ range (d+1), C (c (P.coeff n)) * X^n
  refine ⟨Q,natDegree_sum_le_of_forall_le _ _ (fun n hn => natDegree_mul_le.trans ?_),?_⟩
  · rw [natDegree_C,zero_add]
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (mem_range.mp hn)
  · refine Eq.trans ?_ (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)).symm
    change (mapRingHom q) Q = _
    unfold Q
    rw [map_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [map_mul,map_pow]
    change Polynomial.map _ (C _) * (Polynomial.map _ X)^n = _
    rw [map_C,map_X,hc]

open MvPolynomial in
theorem assemble_mv [Finite ι] (p : ∀ i, MvPolynomial ι (F i))
    (hd : ∀ i, (p i).totalDegree ≤ d) :
    ∃ P : MvPolynomial ι (∀ i, F i), ∀ i, P.map (proj F i) = p i := by
  let S := (Finsupp.finite_of_degree_le (σ := ι) d).toFinset
  let P : MvPolynomial ι (∀ i, F i) :=
    ∑ e ∈ S, MvPolynomial.monomial e (fun i => (p i).coeff e)
  refine ⟨P,fun i => ?_⟩
  have he : (p i).support ⊆ S := by
    intro e he
    simpa [S] using (show e.degree ≤ d from (le_totalDegree he).trans (hd i))
  unfold P
  rw [map_sum]
  refine Eq.trans (sum_congr rfl (g := fun e => MvPolynomial.monomial e ((p i).coeff e))
    (fun e _ => MvPolynomial.map_monomial _ _ _)) ?_
  refine Eq.trans (sum_subset he (fun e _ h => ?_)).symm (support_sum_monomial_coeff _)
  simp [MvPolynomial.notMem_support_iff.mp h]

end BeyondBox.Generic
