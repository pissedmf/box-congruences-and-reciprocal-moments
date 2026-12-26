module

public import BeyondBox.Geometry.Pivots

/-!
# A bound for chains of output subgroups

The partition uses the dimension of the output space, which can differ
from the number of digits. Cardinality gives a rank function directly.
-/

@[expose] public section

noncomputable section

open Finset

namespace BeyondBox.Cut

variable {W : Type*} [AddCommGroup W]

/-- Only the length of strict chains enters the common direction argument. -/
structure Height (W : Type*) [AddCommGroup W] (m : ℕ) where
  rank : AddSubgroup W → ℕ
  bound : ∀ T, rank T ≤ m
  strict : StrictMono rank

variable {p : ℕ} [Fact p.Prime] {κ : Type*} [Fintype κ]

def primeHeight (p : ℕ) [Fact p.Prime] (κ : Type*) [Fintype κ] :
    Height (κ → ZMod p) (Fintype.card κ) where
  rank T := Nat.log p (Nat.card T)
  bound T := by
    classical
    obtain ⟨J,_,he⟩ := Pivots.pivot T
    rw [he, Nat.log_pow (Fact.out : p.Prime).one_lt]
    exact J.card_le_univ
  strict := by
    classical
    intro S T h
    have hc : Nat.card S < Nat.card T := by
      change Nat.card (S : Set (κ → ZMod p)) < Nat.card (T : Set (κ → ZMod p))
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr h)
    obtain ⟨I,_,hi⟩ := Pivots.pivot S
    obtain ⟨J,_,hj⟩ := Pivots.pivot T
    have hp := (Fact.out : p.Prime).one_lt
    rw [hi, hj] at hc
    change Nat.log p (Nat.card S) < Nat.log p (Nat.card T)
    rw [hi, hj, Nat.log_pow hp, Nat.log_pow hp]
    exact (Nat.pow_lt_pow_iff_right hp).mp hc

end BeyondBox.Cut
