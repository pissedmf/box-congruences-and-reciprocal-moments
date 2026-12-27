module

public import BeyondBox.BilliardLaw.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.PSeries

/-!
# Poisson walk weights and nonnegative ballot estimates
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw

abbrev Counts (m : ℕ) := Fin m → ℕ

variable {m j r h : ℕ}

def used (n : Counts m) (j : ℕ) := ∑ k : Fin m with k.val < j, n k

def height (n : Counts m) (j : ℕ) := j - used n j

def Above (n : Counts m) : Prop := ∀ j ≤ m, used n j ≤ j

def Return (n : Counts m) : Prop := Above n ∧ used n m = m

def FromHeight (h : ℕ) (n : Counts m) : Prop :=
  (∀ j ≤ m, used n j ≤ j + h) ∧ used n m = m + h

def weight (n : Counts m) : ℝ := ∏ j, exp (-1) / (n j).factorial

def decay (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1) ^ (3 / 2 : ℝ)

def visit (n : Counts m) (j : ℕ) : ℝ := 1 / (2 : ℝ) ^ height n j

def Restricted (m : ℕ) (C : ℝ) {l : ℕ} (n : Counts l) : Prop :=
  Above n ∧ ∀ j ≤ l, (height n j : ℝ) ≤ C + (1 / 20 : ℝ) * ((m - j : ℕ) : ℝ)

def Excursion (C : ℝ) (n : Counts m) : Prop :=
  Restricted m C n ∧ used n m = m ∧ ∑ j ∈ range (m+1), visit n j ≤ C

/-- Addario-Berry and Reed, Ballot theorems for random walks with finite
variance, Theorem 1, specialized to the two signs of 1 minus Poisson(1).
The reverse estimate uses time reversal. Only the lower bound at zero is used. -/
structure Ballot (A : ℝ) : Prop where
  large : 1 ≤ A
  forward : ∀ {m h : ℕ} (s : Finset (Counts m)),
    (∀ n ∈ s, Above n ∧ height n m = h) →
    ∑ n ∈ s, weight n ≤ A * (h+1 : ℝ) * decay m
  reverse : ∀ {m h : ℕ} (s : Finset (Counts m)),
    (∀ n ∈ s, FromHeight h n) →
    ∑ n ∈ s, weight n ≤ A * (h+1 : ℝ) * decay m
  bridge : ∀ m : ℕ, ∃ s : Finset (Counts m), (∀ n ∈ s, Return n) ∧
    decay m / A ≤ ∑ n ∈ s, weight n

theorem used_all (n : Counts m) : used n m = ∑ i, n i := by
  rw [used, filter_true_of_mem (fun i _ => i.isLt)]

theorem used_step (n : Counts m) (j : Fin m) :
    used n (j.val + 1) = used n j.val + n j := by
  have he : (univ.filter fun i : Fin m => i.val < j.val + 1) =
      insert j (univ.filter fun i : Fin m => i.val < j.val) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [used, he, sum_insert (by simp), add_comm]
  rfl

theorem Above.few {n : Counts m} (hn : Above n) (j : Fin m) : n j ≤ j.val + 1 := by
  have h := hn (j.val + 1) j.isLt
  rw [used_step] at h
  omega

theorem Above.jump {n : Counts m} (hn : Above n) (j : Fin m) :
    n j ≤ height n j.val + 1 := by
  have h := hn (j.val + 1) j.isLt
  rw [used_step] at h
  unfold height
  omega

theorem weight_pos (n : Counts m) : 0 < weight n :=
  prod_pos fun _ _ => by positivity

theorem decay_pos (m : ℕ) : 0 < decay m := by unfold decay; positivity

theorem visit_pos (n : Counts m) (j : ℕ) : 0 < visit n j := by unfold visit; positivity

theorem weight_exact (n : Counts m) :
    weight n = exp (-(m : ℝ)) / ∏ j, ((n j).factorial : ℝ) := by
  rw [weight, prod_div_distrib, Fin.prod_const, ← exp_natCast_mul, mul_neg_one]

def front (n : Counts (j+r)) : Counts j := fun i => n (Fin.castAdd r i)
def back (n : Counts (j+r)) : Counts r := fun i => n (Fin.natAdd j i)

theorem used_front (n : Counts (j+r)) {k : ℕ} (hk : k ≤ j) :
    used (front n) k = used n k := by
  simp only [used, sum_filter, front]
  rw [Fin.sum_univ_add]
  simp [show ∀ i : Fin r, ¬j+i.val < k from fun i => by omega]

theorem used_back (n : Counts (j+r)) (k : ℕ) :
    used n (j + k) = used n j + used (back n) k := by
  rw [← used_front n le_rfl, used_all]
  simp only [used, sum_filter, back, front]
  rw [Fin.sum_univ_add]
  simp [show ∀ i : Fin j, i.val < j + k from fun i => by omega]

theorem split_weight (n : Counts (j+r)) :
    weight n = weight (front n) * weight (back n) := Fin.prod_univ_add _

theorem split_injective : Function.Injective (fun n : Counts (j+r) => (front n, back n)) := by
  intro x y hh
  obtain ⟨hl, hr⟩ := Prod.mk.inj hh
  funext i
  by_cases hi : i.val < j
  · have h := congrFun hl ⟨i.val,hi⟩
    exact h
  let k : Fin r := ⟨i.val-j, by omega⟩
  have he : i = Fin.natAdd j k := Fin.ext (by simp [k]; omega)
  rw [he]
  exact congrFun hr k

end BeyondBox.BilliardTable
