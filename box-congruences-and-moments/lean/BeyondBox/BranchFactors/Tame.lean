module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Tame specialization in the sheet action
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.BranchFactors

/-- Cycle lengths of inertia at one geometric branch point, including fixed sheets. -/
structure Pattern (m : ℕ) where
  cycles : ℕ
  e : Fin cycles → ℕ
  pos : ∀ j, 0 < e j
  moves : ∃ j, 1 < e j
  total : ∑ j, e j = m

variable {m k d p F : ℕ}

namespace Pattern

variable (c : Pattern m)

def index := ∑ j, (c.e j - 1)

def powerIndex (k : ℕ) := ∑ j, (c.e j - Nat.gcd (c.e j) k)

theorem index_pos : 0 < c.index := by
  obtain ⟨j,hj⟩ := c.moves
  exact Nat.lt_of_lt_of_le (by omega : 0 < c.e j - 1)
    (single_le_sum (f := fun i => c.e i - 1) (fun i _ => Nat.zero_le _) (mem_univ j))

theorem index_lt : c.index < m := by
  obtain ⟨j,hj⟩ := c.moves
  refine lt_of_lt_of_eq ?_ c.total
  exact sum_lt_sum (fun i _ => Nat.sub_le _ _) ⟨j,mem_univ _,by omega⟩

@[simp] theorem powerIndex_one : c.powerIndex 1 = c.index := by
  simp [powerIndex,index]

@[simp] theorem powerIndex_zero : c.powerIndex 0 = 0 := by
  simp [powerIndex]

theorem powerIndex_le (k : ℕ) : c.powerIndex k ≤ c.index * k := by
  by_cases hk : k = 0
  · simp [hk]
  have hu : c.powerIndex k ≤ c.index :=
    sum_le_sum fun j _ => Nat.sub_le_sub_left (Nat.gcd_pos_of_pos_left k (c.pos j)) _
  exact hu.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk))

/-- The defect at depth k is at most m times (k - 1), including depth zero. -/
theorem loss_le (k : ℕ) : c.index * k ≤ c.powerIndex k + m * (k - 1) := by
  by_cases hk : k = 0
  · simp [hk]
  conv_rhs => rhs; lhs; rw [← c.total]
  rw [index,powerIndex,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hg := Nat.gcd_le_right (c.e j) (Nat.pos_of_ne_zero hk)
  have he := Nat.gcd_le_left k (c.pos j)
  rw [Nat.sub_mul,one_mul,Nat.mul_sub,mul_one]
  omega

theorem loss_le_real (k : ℕ) :
    (c.index : ℝ) * k - c.powerIndex k ≤ (m : ℝ) * ↑(k-1) := by
  rw [sub_le_iff_le_add,add_comm]
  exact_mod_cast c.loss_le k

end Pattern

/-- Tame specialization data. Discriminant exponents agree with the
sheet index at a single branch point, and vanish off the branch locus. -/
def Tame (m k d : ℕ) : Prop :=
  (k = 0 ∧ d = 0) ∨ ∃ c : Pattern m, d = c.powerIndex k

namespace Tame

theorem ramifies (t : Tame m k d) (hk : k = 1) : 0 < d := by
  rcases t with h|⟨c,rfl⟩
  · omega
  · rw [hk,c.powerIndex_one]
    exact c.index_pos

theorem support (t : Tame m (F.factorization p) d) (hp : p.Prime) (hF : F ≠ 0)
    (hd : 0 < d) : p ∣ F := by
  apply (hp.dvd_iff_one_le_factorization hF).mpr
  by_contra! hn
  have hz : F.factorization p = 0 := by omega
  rcases t with h|⟨c,rfl⟩
  · omega
  · rw [hz,c.powerIndex_zero] at hd
    omega

end Tame

/-- Branch orbits and their degrees, with the Riemann--Hurwitz identity supplied. -/
structure BranchData (ι : Type*) [Fintype ι] (m B : ℕ) where
  degree : ι → ℕ
  pos : ∀ i, 0 < degree i
  cycle : ι → Pattern m
  riemannHurwitz : ∑ i, degree i * (cycle i).index = B
  hyperbolic : 2 * m < B

namespace BranchData

variable {ι : Type*} [Fintype ι] {B : ℕ} (A : BranchData ι m B)

def r := ∑ i, A.degree i

theorem degree_bound : B ≤ A.r * m := by
  refine le_trans A.riemannHurwitz.ge ?_
  rw [r,sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (A.cycle i).index_lt.le

theorem three_le : 3 ≤ A.r := by
  by_contra! he
  have h := A.degree_bound.trans (Nat.mul_le_mul_right m (show A.r ≤ 2 by omega))
  exact (not_le.mpr A.hyperbolic) h

theorem twice_index_lt (i : ι) : 2 * (A.cycle i).index < B :=
  lt_trans (Nat.mul_lt_mul_of_pos_left (A.cycle i).index_lt (by decide)) A.hyperbolic

end BranchData

end BeyondBox.BranchFactors
