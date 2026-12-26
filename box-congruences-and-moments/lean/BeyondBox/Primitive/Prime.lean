module

public import BeyondBox.Primitive.Move

/-!
# Either coordinate can supply the prime
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Primitive

open Point

variable {β A B D : ℝ} {s : Finset Point}

variable {p : ℕ} {v w : Point} {P : ℝ} {S : Finset ℕ}

theorem group_right (ha : 0 < A) (hb : 0 < B) (hd : 0 < D) (h : ∀ v ∈ s, In β A B D v)
    (f : ℕ → ℕ) (hP : 0 < P) (hl : ∀ v ∈ s, P ≤ f v.mul)
    (hu : ∀ v ∈ s, (f v.mul:ℝ) ≤ 3*P) (hy : ∀ v ∈ s, f v.mul ∣ v.y) :
    (s.card:ℝ) ≤ 12*A*B*D+6*(B/P) := by
  have hh : ∀ v ∈ s.image swap, In β B A D v := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact (h w hw).swap
  rw [← card_image_of_injective s swap_injective]
  refine (group_left hb ha hd hh f hP ?_ ?_ ?_).trans_eq (by ring)
  all_goals
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    rw [swap_mul]
  · exact hl _ hw
  · exact hu _ hw
  exact hy _ hw

theorem group (ha : 0 < A) (hb : 0 < B) (hd : 0 < D) (h : ∀ v ∈ s, In β A B D v)
    (f : ℕ → ℕ) (hP : 0 < P) (hl : ∀ v ∈ s, P ≤ f v.mul)
    (hu : ∀ v ∈ s, (f v.mul:ℝ) ≤ 3*P)
    (hf : ∀ v ∈ s, (f v.mul).Prime ∧ f v.mul ∣ v.mul) :
    (s.card:ℝ) ≤ 24*A*B*D+6*(A+B)/P := by
  let a (v : Point) := f v.mul ∣ v.x
  have hh := group_left ha hb hd (s := s.filter a)
    (fun _ hv => h _ (mem_filter.mp hv).1) f hP
    (fun _ hv => hl _ (mem_filter.mp hv).1) (fun _ hv => hu _ (mem_filter.mp hv).1)
    (fun _ hv => (mem_filter.mp hv).2)
  have hj := group_right ha hb hd (s := s.filter (fun v => ¬ a v))
    (fun _ hv => h _ (mem_filter.mp hv).1) f hP
    (fun _ hv => hl _ (mem_filter.mp hv).1) (fun _ hv => hu _ (mem_filter.mp hv).1)
  have he (v) (hv : v ∈ s.filter (fun v => ¬ a v)) : f v.mul ∣ v.y := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hv
    exact ((hf v hs).1.dvd_mul.mp (hf v hs).2).resolve_left hn
  rw [← card_filter_add_card_filter_not a,Nat.cast_add]
  exact (add_le_add hh (hj he)).trans_eq (by ring)

open PrimeBins

def present (S : Finset ℕ) (w : ℕ) := ∃ p ∈ S, p ∣ w

def choosePrime (S : Finset ℕ) (w : ℕ) :=
  if h : present S w then Classical.choose h else 1

theorem selected (h : present S p) : choosePrime S p ∈ S ∧ choosePrime S p ∣ p := by
  rw [choosePrime,dite_eq_left h]
  exact Classical.choose_spec h

end Primitive

end BeyondBox.Pairs
