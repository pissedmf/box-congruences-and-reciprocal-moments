module

public import BeyondBox.LocalTitchmarsh.Family
public import BeyondBox.LocalTitchmarsh.Reference
public import BeyondBox.LocalTitchmarsh.Weighted

/-!
# The labelled-factor count and the full joint law on rectangular subboxes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.SiftTuples (push)

variable {ι β γ : Type*} [Fintype ι] [Nonempty ι] [Fintype β] [Fintype γ]
    {Q : ℕ} {s : ℤ} {I : ι → Segment} {U : Finset ℕ} {B z : ℝ}

/-- A choice of primary and reserve searches for every simultaneous choice of boxes.
The primary success event and the double failure event stay fixed. -/
structure Input (β γ : Type*) [Fintype β] [Fintype γ] (Q : ℕ) (I : ι → Segment)
    (s : ℤ) (U : Finset ℕ) (B z : ℝ) where
  F : Finset (State Q I)
  D : Finset (State Q I)
  K : (ℕ → Subboxes I) → State Q I → β → ℝ
  J : (ℕ → Subboxes I) → State Q I → γ → ℝ
  estimates : ∀ g, Budget (Fintype.card ι) s.natAbs Q (realVolume I) B z
    (μ s) (ν s) F D (K g) (J g)
  read : ∀ g, ∃ f : β → Option (ℕ × Valuations ι U),
    ∀ t b, K g t b ≠ 0 → f b = displayed U g t
  model : Reference Q I s U (realVolume I * B)

def countError (Q : ℕ) (I : ι → Segment) (s : ℤ) (w : (Option ι → ℕ) → ℝ) :=
  ∑ q ∈ Ico Q (2 * Q), ⨆ J : Subboxes I,
    |(∑ x ∈ grid J.val, w (place q x)) - mainMass s q J.val|

def lawError (Q : ℕ) (I : ι → Segment) (s : ℤ) (U : Finset ℕ) :=
  ∑ q ∈ Ico Q (2 * Q), ⨆ J : Subboxes I, ∑' y,
    |push (grid J.val) (valuationOf U) (fun x => mangoldtValue s (place q x)) y -
      mainMass s q J.val * observed U s q y|

namespace Input

variable (d : Input β γ Q I s U B z)
include d

theorem weighted (w : (Option ι → ℕ) → ℝ)
    (he : ∑ t : State Q I, |μ s t - w t.val| ≤ Q * realVolume I * B) :
    countError Q I s w ≤ (15 + 4 * blockConstant (Fintype.card ι) s.natAbs) *
      (Q * realVolume I * B) := by
  have h := weighted_count (μ' := fun t : State Q I => w t.val) (m := fun t => t.val none)
    (box := fun (J : Subboxes I) t => inside J.val (sides t.val)) (label := mark U)
    (T := fun q J => mainMass s q J.val)
    d.estimates d.read (fun _ hq J => d.model.mass hq J) he
  refine le_trans (le_of_eq (sum_congr rfl fun q hq => ?_)) h
  apply congrArg iSup
  funext J
  rw [sum_at_modulus (ambient_cover hq J)]
  rfl

theorem labelled_factors :
    countError Q I s (mangoldtValue s) ≤ (15 + 4 * blockConstant (Fintype.card ι) s.natAbs) *
      (Q * realVolume I * B) := by
  apply d.weighted
  have h := d.estimates (fun _ => default)
  simp only [μ, sub_self, abs_zero, sum_const_zero]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h.volume.le) h.rate

theorem weighted_primes {t X : ℕ} (hX : 0 < X)
    (hN : ∀ x ∈ ambient Q I, (∏ i, x i) ∈ Ioc 0 X)
    (hY : ∀ x ∈ ambient Q I, shiftedValue s x ∈ Ioc 0 X)
    (he : multiplicityBudget (Fintype.card (Option ι)) t X * (2 * √(X : ℝ) * Real.log X) ≤
      Q * realVolume I * B) :
    countError Q I s (orderedPrime s) ≤ (15 + 4 * blockConstant (Fintype.card ι) s.natAbs) *
      (Q * realVolume I * B) :=
  d.weighted _ ((powers_on_domain t hX hN hY).trans he)

theorem joint_law :
    lawError Q I s U ≤ (14 + 4 * blockConstant (Fintype.card ι) s.natAbs) *
      (Q * realVolume I * B) := by
  have h := budget_law (m := fun t : State Q I => t.val none)
    (box := fun J : Subboxes I => fun t => inside J.val (sides t.val)) (label := mark U)
    (W := fun q J y => mainMass s q J.val * observed U s q y)
    d.estimates d.read (fun _ hq J A => by
      refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) (d.model.atoms hq J A)
      unfold mark
      refine congrArg (fun u : ℝ => |u - _|) (sum_congr rfl fun t _ => ?_)
      split_ifs <;> rfl)
  refine le_trans (le_of_eq (sum_congr rfl fun q hq => ?_)) h
  apply congrArg iSup
  funext J
  apply tsum_congr
  intro y
  unfold mark μ
  rw [atom_at_modulus (ambient_cover hq J)]
  rfl

end Input

end BeyondBox.LocalTitchmarsh
