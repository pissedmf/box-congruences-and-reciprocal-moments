module

public import BeyondBox.BilliardTable.Walk
public import Mathlib.Data.Fin.Rev

/-!
# The strict finite-variance ballot theorem and its two weak forms
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw

variable {m h : ℕ}

/-- Partial sums of 1 minus the count are positive, ending at h+1. -/
def StrictPlus (h : ℕ) (n : Counts (m+1)) :=
  (∀ j ≤ m, used n (j+1) ≤ j) ∧ used n (m+1) + h = m

/-- Partial sums of the count minus 1 are positive, ending at h+1. -/
def StrictMinus (h : ℕ) (n : Counts (m+1)) :=
  (∀ j ≤ m, j+2 ≤ used n (j+1)) ∧ used n (m+1) = m+h+2

/-- Exactly the two sign specializations of the strict-ballot theorem of
Addario-Berry and Reed for Poisson(1) counts. Interval length one selects
one lattice endpoint. The lower bound is only used at endpoint one. -/
structure StrictBallot (A : ℝ) : Prop where
  large : 1 ≤ A
  plus : ∀ {m h : ℕ} (s : Finset (Counts (m+1))), (∀ n ∈ s, StrictPlus h n) →
    ∑ n ∈ s, weight n ≤ A * (h+1 : ℝ) * decay m
  minus : ∀ {m h : ℕ} (s : Finset (Counts (m+1))), (∀ n ∈ s, StrictMinus h n) →
    ∑ n ∈ s, weight n ≤ A * (h+1 : ℝ) * decay m
  lower : ∀ m, ∃ s : Finset (Counts (m+1)), (∀ n ∈ s, StrictPlus 0 n) ∧
    decay m / A ≤ ∑ n ∈ s, weight n

def push (a : ℕ) (n : Counts m) : Counts (m+1) := Fin.cons a n

def reversePath (n : Counts m) : Counts m := fun i => n i.rev

theorem push_injective (a : ℕ) : Function.Injective (push (m := m) a) := by
  intro x y h
  funext j
  simpa [push] using congrFun h j.succ

theorem reverse_injective : Function.Injective (reversePath (m := m)) := by
  intro x y h
  funext j
  simpa [reversePath] using congrFun h j.rev

theorem push_used (a : ℕ) (n : Counts m) (j : ℕ) :
    used (push a n) (j+1) = a + used n j := by
  simp only [used, sum_filter]
  rw [Fin.sum_univ_succ]
  simp [push]

theorem push_weight (a : ℕ) (n : Counts m) :
    weight (push a n) = (exp (-1) / a.factorial) * weight n := by
  rw [weight, Fin.prod_univ_succ]
  simp [push,weight]

theorem reverse_weight (n : Counts m) : weight (reversePath n) = weight n :=
  Equiv.prod_comp (Fin.revPerm (n := m)) (fun j => exp (-1) / (n j).factorial)

theorem reverse_used (n : Counts m) (j : ℕ) :
    used (reversePath n) j + used n (m-j) = used n m := by
  have he : used (reversePath n) j = ∑ i : Fin m, if m-j ≤ i.val then n i else 0 := by
    rw [used, sum_filter]
    refine Fintype.sum_equiv (Fin.revPerm (n := m)) _ _ (fun i => ?_)
    change (if i.val < j then n i.rev else 0) = (if m-j ≤ i.rev.val then n i.rev else 0)
    rw [Fin.val_rev]
    split_ifs <;> first | rfl | omega
  rw [he, used_all, used, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega

theorem plus_path {n : Counts m} (hn : Above n) (he : height n m = h) :
    StrictPlus h (push 0 n) := by
  constructor
  · intro j hj
    rw [push_used, zero_add]
    exact hn j hj
  rw [push_used, zero_add, ← he, height, Nat.add_sub_of_le (hn m le_rfl)]

theorem minus_path {n : Counts m} (hn : FromHeight h n) :
    StrictMinus h (push 2 (reversePath n)) := by
  constructor
  · intro j hj
    rw [push_used]
    have hu := hn.1 (m-j) (by omega)
    have he := reverse_used n j
    rw [hn.2] at he
    omega
  have he := reverse_used n m
  rw [Nat.sub_self, show used n 0 = 0 by simp [used], add_zero, hn.2] at he
  rw [push_used, he, add_comm]

theorem recover_path {u : Counts (m+1)} (hu : StrictPlus 0 u) :
    push 0 (Fin.tail u) = u ∧ Return (Fin.tail u) := by
  have hh : push (u 0) (Fin.tail u) = u := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [push]
    rfl
  have h₀ := hu.1 0 (Nat.zero_le m)
  rw [← hh, push_used] at h₀
  have he : u 0 = 0 := by omega
  rw [he] at hh
  refine ⟨hh,?_,?_⟩
  · intro j hj
    have h := hu.1 j hj
    rw [← hh, push_used, zero_add] at h
    exact h
  have h := hu.2
  rw [← hh, push_used, zero_add, add_zero] at h
  exact h

end BeyondBox.BilliardTable

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw

theorem strict_to_ballot {A : ℝ} (b : StrictBallot A) : Ballot (2*exp 1*A) := by
  have hp := exp_pos 1
  have hA := zero_lt_one.trans_le b.large
  have he : 1 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hs : A ≤ 2 * exp 1 * A :=
    le_mul_of_one_le_left hA.le (by linarith)
  refine ⟨b.large.trans hs, ?_, ?_, ?_⟩
  · intro m h s ht
    have hu := b.plus (h := h) (s.image (push 0)) (by
      intro v hv
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
      exact plus_path (ht n hn).1 (ht n hn).2)
    rw [sum_image (push_injective 0).injOn] at hu
    simp only [push_weight, Nat.factorial_zero, Nat.cast_one, div_one, ← mul_sum, exp_neg] at hu
    have hx := mul_le_mul_of_nonneg_left hu hp.le
    rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at hx
    refine hx.trans ?_
    have hd := decay_pos m
    linarith only [show 0 ≤ exp 1 * (A * (h+1:ℝ) * decay m) by positivity]
  · intro m h s ht
    let f (n : Counts m) := push 2 (reversePath n)
    have hi : Function.Injective f := (push_injective 2).comp reverse_injective
    have hu := b.minus (h := h) (s.image f) (by
      intro v hv
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
      exact minus_path (ht n hn))
    rw [sum_image hi.injOn] at hu
    simp only [f, push_weight, reverse_weight, ← mul_sum, exp_neg] at hu
    have hh : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hh] at hu
    have hx := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * exp 1)
    rw [← mul_assoc, show 2*exp 1 * ((exp 1)⁻¹ / 2) = 1 by field_simp, one_mul] at hx
    linarith only [hx]
  intro m
  obtain ⟨s,ht,hw⟩ := b.lower m
  let f (u : Counts (m+1)) : Counts m := Fin.tail u
  let v := s.image f
  have hv : v.image (push 0) = s := by
    rw [show v = s.image f from rfl, image_image]
    calc
      _ = s.image id := image_congr (fun u hu => (recover_path (ht u hu)).1)
      _ = s := image_id
  refine ⟨v,?_,?_⟩
  · intro n hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    exact (recover_path (ht _ hu)).2
  rw [← hv, sum_image (push_injective 0).injOn] at hw
  simp only [push_weight, Nat.factorial_zero, Nat.cast_one, div_one, ← mul_sum] at hw
  refine (div_le_div_of_nonneg_left (decay_pos _).le hA hs).trans (hw.trans ?_)
  have hn := sum_nonneg (s := v) (fun n _ => (weight_pos n).le)
  exact mul_le_of_le_one_left hn (exp_le_one_iff.mpr (by norm_num))

end BeyondBox.BilliardTable
