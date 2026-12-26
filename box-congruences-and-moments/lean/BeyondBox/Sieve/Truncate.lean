module

public import BeyondBox.Pairs.Retained

/-!
# Bonferroni's inequality in a finite product space
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

namespace Sieve

variable {α : Type*} [DecidableEq α]

def subsets (s : Finset α) (k : ℕ) := s.powerset.filter fun t => t.card ≤ k

def first (s : Finset α) (f : α → ℝ) (k : ℕ) :=
  ∑ t ∈ subsets s k, ∏ i ∈ t, -f i

theorem insert_sum {s : Finset α} {x : α} (hx : x ∉ s) (g : Finset α → ℝ) :
    ∑ t ∈ (insert x s).powerset, g t =
      ∑ t ∈ s.powerset, g t + ∑ t ∈ s.powerset, g (insert x t) := by
  have he (t) (h : t ∈ s.powerset) : x ∉ t := fun hh => hx (mem_powerset.mp h hh)
  have hd : Disjoint s.powerset (s.powerset.image (insert x)) := by
    apply disjoint_left.mpr
    intro t ht hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    exact he _ ht (mem_insert_self _ _)
  rw [powerset_insert,sum_union hd]
  congr 1
  refine sum_image ?_
  intro t ht v hv h
  have hm := congrArg (fun s : Finset α => s.erase x) h
  simpa [he _ ht,he _ hv] using hm

theorem recur {s : Finset α} {x : α} (hx : x ∉ s) (f : α → ℝ) (k : ℕ) :
    first (insert x s) f (k+1) = first s f (k+1) - f x * first s f k := by
  simp only [first,subsets,sum_filter]
  rw [insert_sum hx,sub_eq_add_neg,← neg_mul,mul_sum]
  congr 1
  apply sum_congr rfl
  intro t ht
  have hn : x ∉ t := fun h => hx (mem_powerset.mp ht h)
  simp only [card_insert_of_notMem hn,Nat.add_le_add_iff_right,prod_insert hn,mul_ite,mul_zero]

theorem alternating {s : Finset α} {f : α → ℝ} (h : ∀ i ∈ s, f i ∈ Set.Icc 0 1) (k : ℕ) :
    0 ≤ (-1:ℝ)^k * (first s f k - ∏ i ∈ s, (1 - f i)) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [first,subsets,sum_filter]
  | @insert x s hx ih =>
    have hs (i) (hi : i ∈ s) := h i (mem_insert_of_mem hi)
    have hf := h x (mem_insert_self _ _)
    cases k with
    | zero =>
      have he : subsets (insert x s) 0 = {∅} := by ext t; simp [subsets]; grind
      rw [first,he,sum_singleton,prod_empty,pow_zero,one_mul,sub_nonneg]
      exact prod_le_one₀ (fun i hi => sub_nonneg.mpr (h i hi).2)
        fun i hi => sub_le_self _ (h i hi).1
    | succ k =>
      rw [recur hx,prod_insert hx]
      have ha := ih hs (k+1)
      have hb := mul_nonneg hf.1 (ih hs k)
      rw [pow_succ] at ha ⊢
      linarith

theorem upper {s : Finset α} {f : α → ℝ} (h : ∀ i ∈ s, f i ∈ Set.Icc 0 1)
    {k : ℕ} (hk : Even k) : ∏ i ∈ s, (1 - f i) ≤ first s f k := by
  have he := alternating h k
  rwa [hk.neg_one_pow,one_mul,sub_nonneg] at he

end Sieve

end BeyondBox.Pairs
