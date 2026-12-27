module

public import BeyondBox.TwistEuler.Base
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finsupp.Encodable

/-!
# Moduli and factorization of prime assignments
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open BeyondBox.TwistDirections

variable {n : ℕ} {S : Finset ℕ}

theorem State.ext {x y : State n} (hi : x.i = y.i) (hh : x.h = y.h) : x = y := by
  cases x <;> cases y <;> simp_all [State.i,State.h]

instance : Countable (State n) :=
  Function.Injective.countable (f := fun x : State n => (x.i,x.h))
    (fun _ _ h => State.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem m0_pos (q : P n S) : 0 < m0 q := by
  apply prod_pos
  intro p hp
  split
  · exact pow_pos (q.property _ hp).1.pos _
  · exact zero_lt_one

theorem mi_pos (q : P n S) (i : Fin (n+1)) : 0 < mi q i := by
  apply prod_pos
  intro p hp
  split
  · exact pow_pos (q.property _ hp).1.pos _
  · exact zero_lt_one

theorem m_pos (q : P n S) : 0 < m q :=
  mul_pos (m0_pos q) (prod_pos fun i _ => mi_pos q i)

theorem m_eq (q : P n S) : m q = ∏ p ∈ q.val.support, p^(q.val p).h := by
  rw [m, modulus, m0]
  unfold mi
  rw [Finset.prod_comm (s := univ), ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ S
  · simp [hp]
  · simp [hp]

theorem m_factorization (q : P n S) (p : ℕ) :
    (m q).factorization p = (q.val p).h := by
  rw [m_eq, Nat.factorization_prod_apply (fun j hj => pow_ne_zero _ (q.property j hj).1.ne_zero)]
  by_cases hp : p ∈ q.val.support
  · rw [sum_eq_single_of_mem p hp, Nat.factorization_pow_self (q.property p hp).1]
    intro j hj hjp
    rw [(q.property j hj).1.factorization_pow, Finsupp.single_eq_of_ne hjp.symm]
  · rw [Finsupp.notMem_support_iff.mp hp, State.h_zero]
    refine sum_eq_zero fun j hj => ?_
    rw [(q.property j hj).1.factorization_pow, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hj hp).symm]

theorem support_eq (q : P n S) : q.val.support = (m q).primeFactors := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, Finsupp.mem_support_iff, m_factorization]
  exact ⟨fun h => (State.h_pos h).ne', fun h hz => h (by rw [hz,State.h_zero])⟩

end BeyondBox.TwistEuler
