module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith

/-!
# Exact moment counts for ordered collisions in distinct elements
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.Frontiers

variable {X Y : Type*}

def fibre (s : Finset X) (f : X → Y) (y : Y) := s.filter fun x => f x = y

/-- Ordered pairs of distinct members with equal images. -/
def collisions (s : Finset X) (f : X → Y) :=
  s.offDiag.filter fun p => f p.1 = f p.2

theorem fibre_total (s : Finset X) (f : X → Y) :
    ∑ y ∈ s.image f, (fibre s f y).card = s.card :=
  (card_eq_sum_card_image f s).symm

theorem collisions_total (s : Finset X) (f : X → Y) :
    ∑ y ∈ s.image f, (fibre s f y).offDiag.card = (collisions s f).card := by
  have hm : (collisions s f : Set (X × X)).MapsTo (fun p => f p.1) (s.image f) := by
    intro p hp
    exact mem_image_of_mem f (mem_offDiag.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun y _ => congrArg card ?_
  ext ⟨x,z⟩
  simp only [fibre,collisions,mem_offDiag,mem_filter]
  constructor
  · rintro ⟨⟨hx,hx'⟩,⟨hz,hz'⟩,hne⟩
    exact ⟨⟨⟨hx,hz,hne⟩,hx'.trans hz'.symm⟩,hx'⟩
  rintro ⟨⟨⟨hx,hz,hne⟩,h⟩,hx'⟩
  exact ⟨⟨hx,hx'⟩,⟨hz,h.symm.trans hx'⟩,hne⟩

theorem fibre_second (s : Finset X) (f : X → Y) :
    ∑ y ∈ s.image f, (fibre s f y).card^2 = s.card + (collisions s f).card := by
  calc
    _ = ∑ y ∈ s.image f, ((fibre s f y).card + (fibre s f y).offDiag.card) := by
      refine sum_congr rfl fun y _ => ?_
      rw [offDiag_card,sq]
      have hh : ∀ k : ℕ, k ≤ k*k := by
        intro k
        cases k with
        | zero => decide
        | succ n => nlinarith
      exact (Nat.add_sub_of_le (hh _)).symm
    _ = _ := by rw [sum_add_distrib,fibre_total,collisions_total]

private theorem fibre_gap (u : Finset X) : 2*u.card ≤ 2 + u.offDiag.card := by
  rw [offDiag_card]
  have h : ∀ k : ℕ, 3*k ≤ 2 + k*k := by
    intro k
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ n => nlinarith
  have := h u.card
  omega

/-- Each extra member of a fibre accounts for at least two ordered collisions. -/
theorem double_excess (s : Finset X) (f : X → Y) :
    2*s.card ≤ 2*(s.image f).card + (collisions s f).card := by
  have h := sum_le_sum (s:=s.image f) fun y _ => fibre_gap (fibre s f y)
  rw [← mul_sum,fibre_total,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,collisions_total,
    mul_comm (s.image f).card] at h
  exact h

/-- Cauchy--Schwarz with the diagonal restored. -/
theorem second_bound (s : Finset X) (f : X → Y) :
    s.card^2 ≤ (s.image f).card * (s.card + (collisions s f).card) := by
  have h := sum_mul_sq_le_sq_mul_sq (s.image f) (fun _ => (1:ℕ))
    (fun y => (fibre s f y).card)
  simpa only [one_mul,one_pow,fibre_total,fibre_second,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using h

end BeyondBox.Frontiers
