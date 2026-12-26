module

public import BeyondBox.Size.Invariant
public import BeyondBox.Jet.Relation

/-!
# Laurent bounds for every derivative of a monomial
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

variable {U : Stream ι}

variable {V : Window U} {a : ℕ}

open Jet

local instance : Module ℤ U.Limit := AddCommGroup.toIntModule _

namespace Window

variable {B : Derivation ℤ U.Limit U.Limit} {x y : U.Limit} {b : ℕ}

def HasCost (V : Window U) (B : Derivation ℤ U.Limit U.Limit)
    (x : U.Limit) (a : ℕ) : Prop := ∀ i, V.Short a (jet B i x)

theorem HasCost.derive (h : V.HasCost B x a) : V.HasCost B (B x) a := by
  intro i
  exact h (i+1)

theorem jet_add (i : ℕ) : jet B i (x+y) = jet B i x + jet B i y := by
  induction i with
  | zero => rfl
  | succ i ih => rw [step,ih,map_add,step,step]

theorem HasCost.mul (h : V.HasCost B x a) (g : V.HasCost B y b) :
    V.HasCost B (x*y) (a+b) := by
  intro i
  induction i generalizing x y with
  | zero => exact (h 0).mul (g 0)
  | succ i ih =>
    change V.Short _ (jet B i (B (x*y)))
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y,jet_add]
    exact (ih h g.derive).add (ih h.derive g)

theorem cost_one : V.HasCost B 1 0 := by
  have hz : ∀ i, jet B i 0 = 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [step,ih,map_zero]
  rintro (_|i)
  · exact V.one
  change V.Short _ (jet B i (B 1))
  rw [Derivation.map_one_eq_zero,hz]
  exact V.zero _

theorem HasCost.pow (h : V.HasCost B x a) (n : ℕ) :
    V.HasCost B (x^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero,zero_mul]; exact cost_one
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul h

theorem prod {J : Type*} (s : Finset J) (f : J → U.Limit)
    (h : ∀ j ∈ s, V.Short a (f j)) : V.Short (s.card*a) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => rw [card_empty,zero_mul,prod_empty]; exact V.one
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.succ_mul,add_comm,prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem wronskian_short {m : ℕ} {f : Fin m → U.Limit}
    (h : ∀ i, V.HasCost B (f i) a) : V.Short (m*a) (wronskian B f) := by
  rw [wronskian,Matrix.det_apply']
  apply Window.sum
  intro σ _
  have hh := Window.prod (a := a) univ (fun i => (matrix B f) (σ i) i)
    (fun i _ => h i (σ i).val)
  rw [card_univ,Fintype.card_fin] at hh
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he
  · simpa only [he,Units.val_one,Int.cast_one,one_mul] using hh
  simpa only [he,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul] using hh.neg

end Window

end BeyondBox.Size
