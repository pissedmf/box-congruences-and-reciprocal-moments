module

public import BeyondBox.LocalTitchmarsh.Kernel
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Observable subboxes and joint classes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

variable {α β γ : Type*} [Fintype α] [Fintype β]

/-- A label with a distinguished discarded value. -/
def observe (m : α → ℕ) (box : ℕ → α → Prop) (label : α → γ) (a : α) : Option (ℕ × γ) :=
  if box (m a) a then some (m a, label a) else none

/-- The mass of one observable class in one subbox. -/
def atom (μ : α → ℝ) (m : α → ℕ) (box : ℕ → α → Prop) (label : α → γ)
    (q : ℕ) (b : γ) : ℝ :=
  ∑ a, if m a = q ∧ box q a ∧ label a = b then μ a else 0

variable {K : α → β → ℝ} {F : Finset α}
  {m : α → ℕ} {box : ℕ → α → Prop} {label : α → γ}

omit [Fintype α] [Fintype β] in
/-- Adding the failure branch preserves any observable of the success record. -/
theorem extend_decoder {τ : Type*} (f : α → τ) (g : β → τ)
    (h : ∀ a b, K a b ≠ 0 → g b = f a) :
    ∀ a c, fullRecord K F a c ≠ 0 → Sum.elim g f c = f a := by
  intro a c hc
  cases c with
  | inl b => exact h a b hc
  | inr i =>
    have h' : a = i := by
      by_contra hne
      simp [fullRecord, hne] at hc
    subst i
    rfl

/-- Recovering the modulus, box membership and joint label makes the whole array
of signed discrepancies a coarsening of the records. -/
theorem atom_coarsening (μ ν : α → ℝ) (hrow : ∀ a, ∑ b, K a b = 1)
    (decode : β → Option (ℕ × γ))
    (h : ∀ a b, K a b ≠ 0 → decode b = observe m box label a)
    (q : ℕ) (z : γ) :
    atom μ m box label q z - atom ν m box label q z =
    ∑ b, if decode b = some (q, z) then (∑ a, (μ a - ν a) * K a b) else 0 := by
  unfold atom
  rw [← sum_sub_distrib]
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have hiff : observe m box label a = some (q, z) ↔ m a = q ∧ box q a ∧ label a = z := by
    by_cases hq : m a = q
    · simp [observe, hq]
    · simp [observe, hq]
  have he (b : β) :
      (if decode b = some (q, z) then (μ a - ν a) * K a b else 0) =
      (if m a = q ∧ box q a ∧ label a = z then μ a - ν a else 0) * K a b := by
    by_cases h0 : K a b = 0
    · simp [h0]
    · simp [h a b h0, hiff, ite_mul]
  simp_rw [he]
  rw [← mul_sum, hrow, mul_one]
  split <;> simp

/-- One contraction controls arbitrarily many classes at once, uniformly over all
finite sets of labels. No cardinality penalty for the labels occurs. -/
theorem atom_contraction (μ ν : α → ℝ) (hK : Success K F)
    (decode : β → Option (ℕ × γ))
    (h : ∀ a b, K a b ≠ 0 → decode b = observe m box label a)
    (Q : Finset ℕ) (A : Finset γ) :
    ∑ q ∈ Q, ∑ z ∈ A, |atom μ m box label q z - atom ν m box label q z| ≤
      recordNorm (fullRecord K F) μ ν := by
  let f := Sum.elim decode (observe m box label)
  let d (b : β ⊕ α) := ∑ a, (μ a - ν a) * fullRecord K F a b
  have hc (q : ℕ) (z : γ) :
      |atom μ m box label q z - atom ν m box label q z| ≤
      ∑ b, if f b = some (q, z) then |d b| else 0 := by
    rw [atom_coarsening μ ν hK.full_row f (extend_decoder _ _ h)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    change |if f b = some (q, z) then d b else 0| ≤ _
    split <;> simp
  refine (sum_le_sum fun q _ => sum_le_sum fun z _ => hc q z).trans ?_
  rw [← sum_product', sum_comm]
  apply sum_le_sum
  intro b _
  change (∑ i ∈ Q ×ˢ A, if f b = some i then |d b| else 0) ≤ |d b|
  cases f b with
  | none => simp
  | some i =>
    simp only [Option.some.injEq, sum_ite_eq]
    split <;> simp

end BeyondBox.LocalTitchmarsh
