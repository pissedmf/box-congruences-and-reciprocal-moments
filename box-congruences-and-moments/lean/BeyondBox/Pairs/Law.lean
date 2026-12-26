module

public import BeyondBox.Pairs.Character
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite sampling and products of independent draws
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

variable {α : Type*} [Fintype α]

structure Law (α : Type*) [Fintype α] where
  w : α → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

namespace Law

variable (L : Law α) {x y : α → ℝ}

def avg (x : α → ℝ) : ℝ := ∑ i, L.w i * x i

theorem mono (h : ∀ i, x i ≤ y i) : L.avg x ≤ L.avg y :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (L.nonneg i)

@[simp] theorem constant (c : ℝ) : L.avg (fun _ => c) = c := by
  rw [avg,← sum_mul,L.total,one_mul]

theorem bound {c : ℝ} (h : ∀ i, x i ≤ c) : L.avg x ≤ c :=
  (L.mono h).trans_eq (L.constant c)

theorem abs_le : |L.avg x| ≤ L.avg fun i => |x i| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg (L.nonneg i)]

theorem mul (c : ℝ) (x : α → ℝ) : L.avg (fun i => c * x i) = c * L.avg x := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sum {J : Type*} (s : Finset J) (f : α → J → ℝ) :
    L.avg (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, L.avg (fun i => f i j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]

def pi (p : ∀ i, Law (κ i)) : Law (∀ i, κ i) where
  w x := ∏ i, (p i).w (x i)
  nonneg x := prod_nonneg fun i _ => (p i).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun i => (p i).w)]
    simp [Law.total]

theorem independent (p : ∀ i, Law (κ i)) (f : ∀ i, κ i → ℝ) :
    (pi p).avg (fun x => ∏ i, f i (x i)) = ∏ i, (p i).avg (f i) := by
  simp only [avg,pi]
  rw [Fintype.prod_sum (fun i j => (p i).w j * f i j)]
  simp only [prod_mul_distrib]

end Product

theorem draws (n : ℕ) (f : α → ℝ) :
    (pi (fun _ : Fin n => L)).avg (fun x => ∏ i, f (x i)) = L.avg f ^ n := by
  rw [independent (fun _ : Fin n => L) (fun _ => f),prod_const,card_univ,Fintype.card_fin]

end Law

end BeyondBox.Pairs
