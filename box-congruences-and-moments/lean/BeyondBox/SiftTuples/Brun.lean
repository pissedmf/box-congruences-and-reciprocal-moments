module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# A finite Brun sieve with intersection errors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {α ι : Type*}

private theorem first_terms {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    y ^ (j + 1) + ↑(j + 1) * x * y ^ j ≤ (x + y) ^ (j + 1) := by
  induction j with
  | zero => simp [add_comm]
  | succ j ih =>
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hy (le_add_of_nonneg_left hx) (j + 1)) hx
    have g := mul_le_mul_of_nonneg_left ih hy
    push_cast at *
    calc
      _ = x * y ^ (j + 1) + y * (y ^ (j + 1) + (↑j + 1) * x * y ^ j) := by ring
      _ ≤ x * (x + y) ^ (j + 1) + y * (x + y) ^ (j + 1) := add_le_add h g
      _ = _ := by ring

private theorem remainder_step {x y H : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hH : 0 ≤ H) (j : ℕ) :
    H * (y ^ (j+1) / ↑(j+1).factorial) + H * x * (y ^ j / ↑j.factorial)
      ≤ H * ((x + y) ^ (j+1) / ↑(j+1).factorial) := by
  have hj : (0 : ℝ) < ↑j.factorial := by exact_mod_cast j.factorial_pos
  have h := first_terms hx hy j
  calc
    _ = H * ((y ^ (j + 1) + ↑(j + 1) * x * y ^ j) / ↑(j+1).factorial) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hp : (0 : ℝ) < ↑(j + 1) := by positivity
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by positivity)) hH

/-- Total absolute discrepancy of the intersections through order `j`. -/
def discrepancies (A : Finset α) (P : Finset ι) (bad : ι → α → Prop)
    (ρ : ι → ℝ) (H : ℝ) (j : ℕ) : ℝ :=
  ∑ T ∈ P.powerset.filter (fun T => T.card ≤ j),
    |((A.filter fun a => ∀ i ∈ T, bad i a).card : ℝ) - H * ∏ i ∈ T, ρ i|

private theorem discrepancies_insert (A : Finset α) (P : Finset ι)
    (bad : ι → α → Prop) (ρ : ι → ℝ) (H : ℝ) (j : ℕ)
    {p : ι} (hp : p ∉ P) :
    discrepancies A (insert p P) bad ρ H (j+1) =
      discrepancies A P bad ρ H (j+1) +
      discrepancies (A.filter (bad p)) P bad ρ (H * ρ p) j := by
  unfold discrepancies
  rw [sum_filter, sum_powerset_insert hp, sum_filter, sum_filter]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have h : p ∉ T := fun ht => hp (mem_powerset.mp hT ht)
  simp only [card_insert_of_notMem h, Nat.add_le_add_iff_right, forall_mem_insert,
    prod_insert h, filter_filter, mul_assoc]

private theorem avoid_split (A : Finset α) (P : Finset ι)
    (bad : ι → α → Prop) (p : ι) :
    ((A.filter fun a => ∀ i ∈ insert p P, ¬bad i a).card : ℝ) =
    ((A.filter fun a => ∀ i ∈ P, ¬bad i a).card : ℝ) -
    (((A.filter (bad p)).filter fun a => ∀ i ∈ P, ¬bad i a).card : ℝ) := by
  have h := card_filter_add_card_filter_not (s := A.filter fun a => ∀ i ∈ P, ¬bad i a) (bad p)
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, Nat.cast_inj, add_comm]
  simpa only [filter_filter, forall_mem_insert, and_comm] using h

/-- Sieve a finite set by any family of exclusions. The main term mass `H` need
not equal the cardinality of the set. The empty intersection pays for the difference.
The proof branches on one test, decrementing the order only on its bad branch. -/
theorem brun (A : Finset α) (P : Finset ι) (bad : ι → α → Prop)
    (ρ : ι → ℝ) (H : ℝ) (j : ℕ)
    (hρ : ∀ i ∈ P, ρ i ∈ Set.Icc (0:ℝ) 1) (hH : 0 ≤ H) :
    |((A.filter fun a => ∀ i ∈ P, ¬bad i a).card : ℝ) - H * ∏ i ∈ P, (1 - ρ i)| ≤
    (∑ T ∈ P.powerset.filter (fun T => T.card ≤ j),
      |((A.filter fun a => ∀ i ∈ T, bad i a).card : ℝ) - H * ∏ i ∈ T, ρ i|) +
      H * ((∑ i ∈ P, ρ i) ^ j / (j.factorial : ℝ)) := by
  change _ ≤ discrepancies A P bad ρ H j + _
  induction P using Finset.induction_on generalizing A H j with
  | empty =>
    simp only [discrepancies, powerset_empty, filter_singleton, card_empty,
      Nat.zero_le, ite_true, sum_singleton, notMem_empty, IsEmpty.forall_iff,
      implies_true, filter_true, prod_empty, sum_empty, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  | @insert p P hp ih =>
    obtain ⟨hx, hP⟩ := (forall_mem_insert _ _ _).mp hρ
    cases j with
    | zero =>
      let T := insert p P
      have hD : discrepancies A T bad ρ H 0 = |(A.card : ℝ) - H| := by
        have he : T.powerset.filter (fun U => U.card ≤ 0) = {∅} := by
          ext U
          simp [card_eq_zero]
          rintro rfl
          exact empty_subset _
        rw [discrepancies, he]
        simp
      rw [hD, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      have hT : ∀ i ∈ T, 0 ≤ 1 - ρ i := fun i hi => sub_nonneg.mpr (hρ i hi).2
      have h1 := mul_le_mul_of_nonneg_left
        (prod_le_one₀ hT (fun i hi => sub_le_self _ (hρ i hi).1)) hH
      have h0 := mul_nonneg hH (prod_nonneg hT)
      have hcard : ((A.filter fun a => ∀ i ∈ T, ¬bad i a).card : ℝ) ≤ A.card := by
        exact_mod_cast card_filter_le _ _
      have hnn : 0 ≤ ((A.filter fun a => ∀ i ∈ T, ¬bad i a).card : ℝ) := by positivity
      rw [abs_le]
      constructor
      · linarith [abs_nonneg ((A.card : ℝ) - H)]
      · linarith [le_abs_self ((A.card : ℝ) - H)]
    | succ j =>
      have h := ih A H (j+1) hP hH
      have g := ih (A.filter (bad p)) (H * ρ p) j hP (mul_nonneg hH hx.1)
      have r := remainder_step hx.1 (sum_nonneg (fun i hi => (hP i hi).1)) hH j
      rw [avoid_split, prod_insert hp, discrepancies_insert _ _ _ _ _ _ hp, sum_insert hp]
      let U := ∏ i ∈ P, (1 - ρ i)
      rw [show H * ((1 - ρ p) * U) = H * U - H * ρ p * U by ring, sub_sub_sub_comm]
      exact (abs_sub _ _).trans ((add_le_add h g).trans <| by
        rw [add_add_add_comm]
        exact add_le_add le_rfl r)

end BeyondBox.SiftTuples
