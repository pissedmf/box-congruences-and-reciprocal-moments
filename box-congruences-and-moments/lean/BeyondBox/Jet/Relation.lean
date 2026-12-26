module

public import BeyondBox.Jet.Invariant
public import BeyondBox.Jet.Subfield
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# A square of monomials instead of the degree simplex
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.Jet

variable {F : Type*} [Field F] {m n : ℕ} {D B : Derivation ℤ F F}

namespace Direction

variable (U : Direction F)

open MvPolynomial

def exponents (i : Fin (n*n)) : Fin 2 →₀ ℕ :=
  let p : Fin n × Fin n := finProdFinEquiv.symm i
  Finsupp.equivFunOnFinite.symm (fun j => if j = 0 then p.1.val else p.2.val)

theorem distinct : Function.Injective (exponents (n := n)) := by
  intro i j he
  have h₁ := congrArg (fun f : Fin 2 →₀ ℕ => f 0) he
  have h₂ := congrArg (fun f : Fin 2 →₀ ℕ => f 1) he
  exact (finProdFinEquiv (m := n) (n := n)).symm.injective
    (Prod.ext (Fin.ext h₁) (Fin.ext h₂))

def XY (i : Fin 2) := if i = 0 then U.X else U.Y

def entry (n : ℕ) (i : Fin (n*n)) : F :=
  U.X^(exponents i 0) * U.Y^(exponents i 1)

theorem tangent_entry (n : ℕ) (i : Fin (n*n)) : U.Tangent (U.entry n i) :=
  (U.horizontal.pow _).mul (U.vertical.pow _)

def polynomial (a : Fin (n*n) → F) :=
  ∑ i, monomial (exponents i) (a i)

theorem entry_coeff (a : Fin (n*n) → F) (i) :
    (polynomial a).coeff (exponents i) = a i := by
  rw [polynomial,coeff_sum,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  rw [coeff_monomial,ite_eq_right (fun h => hj (distinct h.symm))]

theorem small (a : Fin (n*n) → F) : (polynomial a).totalDegree ≤ 2*n := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ =>
    (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  let p : Fin n × Fin n := finProdFinEquiv.symm i
  change p.1.val + p.2.val ≤ 2*n
  omega

def gens : Set F := {x | ∃ j, x = jet U.main j U.X ∨ x = jet U.main j U.Y}

def coeffs := Subfield.closure U.gens

theorem generator {x : F} (h : x ∈ U.gens) : x ∈ U.coeffs :=
  Subfield.subset_closure h

theorem stable (x : F) (hx : x ∈ U.coeffs) : U.main x ∈ U.coeffs := by
  induction hx using Subfield.closure_induction with
  | mem x h =>
    obtain ⟨i,rfl|rfl⟩ := h
    · exact U.generator ⟨i+1,Or.inl (step _ _ _).symm⟩
    exact U.generator ⟨i+1,Or.inr (step _ _ _).symm⟩
  | one => rw [Derivation.map_one_eq_zero]; exact U.coeffs.zero_mem
  | add _ _ _ _ h g => rw [map_add]; exact U.coeffs.add_mem h g
  | neg _ _ h => rw [map_neg]; exact U.coeffs.neg_mem h
  | inv x hx h =>
    rw [Derivation.leibniz_inv,smul_eq_mul]
    exact U.coeffs.mul_mem (U.coeffs.neg_mem
      (U.coeffs.pow_mem (U.coeffs.inv_mem hx) _)) h
  | mul x y hx hy h g =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact U.coeffs.add_mem (U.coeffs.mul_mem hx g) (U.coeffs.mul_mem hy h)

theorem stable_delta (x : F) (hx : x ∈ U.coeffs) : U.delta x ∈ U.coeffs := by
  rw [delta,smul_apply,smul_eq_mul]
  exact U.coeffs.mul_mem (U.coeffs.inv_mem (U.generator ⟨1,Or.inl rfl⟩)) (U.stable _ hx)

theorem small_field (h : wronskian U.delta (U.entry n) = 0) :
    ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧ P.totalDegree ≤ 2*n ∧
      (∀ e, U.delta (P.coeff e) = 0) ∧ eval U.XY P = 0 ∧ ∀ e, P.coeff e ∈ U.coeffs := by
  have hf (i : Fin (n*n)) : U.entry n i ∈ U.coeffs :=
    U.coeffs.mul_mem (U.coeffs.pow_mem (U.generator ⟨0,Or.inl rfl⟩) _)
      (U.coeffs.pow_mem (U.generator ⟨0,Or.inr rfl⟩) _)
  obtain ⟨a,ha,hc,he,hm⟩ := smaller U.coeffs U.stable_delta _ hf h
  refine ⟨polynomial a,?_,small a,?_,?_,?_⟩
  · intro hz
    apply ha
    funext i
    rw [← entry_coeff a i,hz]
    rfl
  · intro e
    rw [polynomial,coeff_sum,map_sum]
    exact sum_eq_zero fun i _ => by rw [coeff_monomial]; split <;> simp [hc]
  · rw [polynomial,map_sum]
    refine (sum_congr rfl ?_).trans he
    intro i _
    rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,mul_comm]
    rfl
  intro e
  rw [polynomial,coeff_sum]
  exact sum_mem fun i _ => by
    rw [coeff_monomial]
    split
    · exact hm i
    exact U.coeffs.zero_mem

theorem relation (h : wronskian U.delta (U.entry n) = 0) :
    ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧ P.totalDegree ≤ 2*n ∧
      (∀ e, U.delta (P.coeff e) = 0) ∧ eval U.XY P = 0 := by
  obtain ⟨P,h₁,h₂,h₃,h₄,_⟩ := U.small_field h
  exact ⟨P,h₁,h₂,h₃,h₄⟩

end Direction

end BeyondBox.Jet
