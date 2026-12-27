module

public import BeyondBox.SphereCaps.Contract
public import BoxMoments.Counting.Tiles
public import Mathlib.Data.Set.Card

/-!
# The cardinality of the literal Euclidean cap
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.SphereCaps

def cap (Q : Form) (c : Vec ℝ) (R : ℝ) (z : Vec ℝ) (r : ℝ) : Set (Vec ℤ) :=
  {x | Q.q (offset c x) = R^2 ∧ Ball z r x}

theorem cap_finite (Q : Form) (c : Vec ℝ) (R : ℝ) (z : Vec ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (cap Q c R z r).Finite := by
  let a := fun i => ⌊z i-r⌋ - 1
  let H := ⌈2*r+2⌉₊
  have hl : 2*r+2 ≤ (H : ℝ) := Nat.le_ceil _
  apply (sites a (fun _ => H)).finite_toSet.subset
  intro x hx
  change x ∈ sites _ _
  rw [mem_sites]
  intro i
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hx.2.coordinate hr i)
  rw [mem_interval]
  unfold a
  constructor
  · exact_mod_cast (show (⌊z i-r⌋ : ℝ) - 1 < (x i : ℝ) by linarith [Int.floor_le (z i-r)])
  exact_mod_cast (show (x i : ℝ) ≤ (⌊z i-r⌋ : ℝ) - 1 + H by
    linarith [Int.lt_floor_add_one (z i-r)])

theorem cap_count {Q : Form} (h : CapBound Q) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
      ∀ (c : Vec ℝ) (R : ℝ) (z : Vec ℝ) (r : ℝ), 0 < R → 0 ≤ r →
        ((cap Q c R z r).ncard : ℝ) ≤ A * (1+r)^ε * (1+r^2/(den c*R)) := by
  intro ε hε
  obtain ⟨A,hA,h⟩ := h ε hε
  refine ⟨A,hA,?_⟩
  intro c R z r hR hr
  let hf := cap_finite Q c R z r hr
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact h c R z r _ hR hr (fun _ hx => hf.mem_toFinset.mp hx)

end BeyondBox.SphereCaps
