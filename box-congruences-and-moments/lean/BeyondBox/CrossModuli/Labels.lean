module

public import BeyondBox.CrossModuli.Select
public import BeyondBox.CrossBase.Main

/-!
# Weights of the affine labels and of the denominator
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.CrossModuli

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

open BeyondBox.TwistCensus BeyondBox.CrossBase

abbrev Label (A B : ℤ) := Fin (factorCount A B)
abbrev Slot (A B : ℤ) := Option (Label A B)
abbrev Choice (A B : ℤ) := Slot A B → ℕ

def infinity (A B : ℤ) : Palette A B := index A B none

def label (A B : ℤ) (i : Label A B) := (infinity A B).succAbove i

theorem label_ne (A B : ℤ) (i : Label A B) : label A B i ≠ infinity A B :=
  Fin.succAbove_ne _ i

theorem label_injective (A B : ℤ) : Function.Injective (label A B) :=
  Fin.succAbove_right_injective

variable {A B : ℤ} (hd : 4*A^3 + 27*B^2 ≠ 0)

def rootsAt : Slot A B → ℕ → ℕ
  | none => fun _ => 1
  | some i => fun p => (colors hd).r p (label A B i)

def MeanData : Prop := ∀ i, FrobenianMean (rootsAt hd i)

include hd in
theorem degree_cap : factorCount A B ≤ 3 := by
  rw [← degree_sum hd]
  calc
    _ = ∑ _f ∈ factors A B, 1 := by simp [factorCount]
    _ ≤ _ := by
      refine sum_le_sum fun f hf => ?_
      have h := (Polynomial.mem_normalizedFactors_iff (branch_ne_zero A B)).mp
        (Multiset.mem_toFinset.mp hf)
      exact h.2.1.natDegree_pos_of_not_isUnit h.1.not_isUnit

include hd in
theorem slot_card : Fintype.card (Slot A B) ≤ 4 := by
  rw [Fintype.card_option,Fintype.card_fin]
  exact Nat.succ_le_succ (degree_cap hd)

def Large (A B : ℤ) (L : ℕ) := ∀ p : ℕ, L < p → p ∉ bad A B

theorem large_eventual (A B : ℤ) : ∀ᶠ L : ℕ in atTop, Large A B L := by
  filter_upwards [eventually_ge_atTop ((bad A B).sup id)] with L hL
  exact fun p h hp => h.not_ge ((le_sup (f:=id) hp).trans hL)

theorem rootsAt_bound {L : ℕ} (hL : Large A B L) (i : Slot A B) (p : ℕ)
    (hp : p.Prime) (hl : L < p) : rootsAt hd i p ≤ 4 := by
  cases i with
  | none => exact (by decide : 1 ≤ 4)
  | some i =>
    have hh := ((colors hd).bounds hd).total p hp (hL p hl)
    exact (single_le_sum (f := (colors hd).r p) (fun _ _ => Nat.zero_le _)
      (mem_univ (label A B i))).trans hh

end BeyondBox.CrossModuli
