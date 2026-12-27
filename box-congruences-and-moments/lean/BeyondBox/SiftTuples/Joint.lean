module

public import BeyondBox.SiftTuples.Tilt
public import BeyondBox.SiftTuples.Columns

/-!
# Tilting arbitrary initial ranges of the independent prime columns
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

abbrev Evidence (ι : Type*) (U : Finset ℕ) (C : ℕ) :=
  (U → ι → Fin (C+1)) × (ι → Bool)

variable {U : Finset ℕ} {C : ℕ} {ι : Type*} [Fintype ι]

/-- The set selector `keep` specifies factors retained at the small cutoff. -/
def partialSeries (k : U → Kind) (keep : U → Prop) (n : ℕ) :=
  ∏ p : U, if keep p then seriesFactor (k p) p.val n else 1

def partialWeight (k : U → Kind) (keep : U → Prop) (y : Evidence ι U C) :=
  ∏ p : U, if keep p then localWeight (k p) p.val (y.1 p) else 1

def phaseLaw (k : U → Kind) (keep : U → Prop) (C : ℕ) (p : U)
    (y : ι → Fin (C+1)) : ℝ :=
  if keep p then tilted (k p) p.val C y else column p.val C y

def jointLaw (k : U → Kind) (keep : U → Prop) (y : Evidence ι U C) :=
  independent (phaseLaw k keep C) y.1 * fairSigns y.2

theorem partialSeries_pos (hp : ∀ p ∈ U, Nat.Prime p) (k : U → Kind)
    (keep : U → Prop) (n : ℕ) : 0 < partialSeries k keep n := by
  refine prod_pos fun p _ => ?_
  split
  · exact seriesFactor_pos (hp p p.property) _ _
  · exact zero_lt_one

theorem weight_identity (hp : ∀ p ∈ U, Nat.Prime p) (k : U → Kind)
    (keep : U → Prop) (y : Evidence ι U C) :
    partialWeight k keep y * evidenceLaw U C y =
      partialSeries k keep (Fintype.card ι) * jointLaw k keep y := by
  unfold partialWeight evidenceLaw partialSeries jointLaw independent
  rw [← mul_assoc, ← mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
  refine congrArg (· * fairSigns y.2) (prod_congr rfl fun p _ => ?_)
  unfold phaseLaw
  by_cases h : keep p
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, tilted,
      mul_div_cancel₀ _ (seriesFactor_pos (hp p p.property) _ _).ne']
  · simp [h]

theorem phaseLaw_nonneg (hp : ∀ p ∈ U, Nat.Prime p) (k : U → Kind)
    (keep : U → Prop) (p : U) (y : ι → Fin (C+1)) :
    0 ≤ phaseLaw k keep C p y := by
  unfold phaseLaw
  split
  · exact tilted_nonneg (hp p p.property) _ y
  · exact column_nonneg (hp p p.property) y

theorem phaseLaw_sum [Nonempty ι] (hp : ∀ p ∈ U, Nat.Prime p) (hc : 0 < C)
    (k : U → Kind) (keep : U → Prop) (p : U) :
    ∑ y : ι → Fin (C+1), phaseLaw k keep C p y = 1 := by
  by_cases h : keep p
  · simp only [phaseLaw, ite_eq_left h, tilted_sum (hp p p.property) hc]
  · simp only [phaseLaw, ite_eq_right h, column_sum]

theorem jointLaw_nonneg (hp : ∀ p ∈ U, Nat.Prime p)
    (k : U → Kind) (keep : U → Prop) (y : Evidence ι U C) : 0 ≤ jointLaw k keep y :=
  mul_nonneg (independent_nonneg (phaseLaw_nonneg hp k keep) y.1)
    (prod_nonneg fun _ _ => by norm_num)

theorem jointLaw_sum [Nonempty ι] (hp : ∀ p ∈ U, Nat.Prime p) (hc : 0 < C)
    (k : U → Kind) (keep : U → Prop) :
    ∑ y : Evidence ι U C, jointLaw k keep y = 1 := by
  unfold jointLaw
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, fairSigns_sum, mul_one]
  unfold independent
  rw [← Fintype.prod_sum]
  simp [phaseLaw_sum hp hc]

def tiltCost (keep : U → Prop) (n : ℕ) : ℝ :=
  ∑ p : U, if keep p then 0 else 8 * (n:ℝ) / (p.val:ℝ)^2

private theorem phase_change [Nonempty ι] (hp : ∀ p ∈ U, Nat.Prime p) (hc : 0 < C)
    (k : U → Kind) (keep : U → Prop) (hs : ∀ p, k p = .shift → keep p) (p : U) :
    (∑ y : ι → Fin (C+1), |phaseLaw k keep C p y - phaseLaw k (fun _ => True) C p y|) ≤
      if keep p then 0 else 8 * (Fintype.card ι:ℝ) / (p.val:ℝ)^2 := by
  have hpr := hp p p.property
  by_cases h : keep p
  · simp [phaseLaw, h]
  · simp only [phaseLaw, ite_eq_right h, ite_true]
    cases hk : k p with
    | shift => exact (h (hs _ hk)).elim
    | modulus =>
      simp only [modulus_tilt hpr, sub_self, abs_zero, sum_const_zero]
      positivity
    | regular =>
      simp_rw [abs_sub_comm (column p.val C _)]
      exact regular_tilt_error hpr hc

private theorem signs_reduce {X : Type*} [Fintype X] (f g : X → ℝ) :
    (∑ y : X × (ι → Bool), |f y.1 * fairSigns y.2 - g y.1 * fairSigns y.2|) =
    ∑ x, |f x - g x| := by
  rw [Fintype.sum_prod_type]
  have hn (b : ι → Bool) : 0 ≤ fairSigns b := prod_nonneg fun _ _ => by norm_num
  refine sum_congr rfl fun x _ => ?_
  simp_rw [← sub_mul, abs_mul, abs_of_nonneg (hn _), ← mul_sum, fairSigns_sum, mul_one]

theorem jointLaw_change [Nonempty ι] (hp : ∀ p ∈ U, Nat.Prime p) (hc : 0 < C)
    (k : U → Kind) (keep : U → Prop) (hs : ∀ p, k p = .shift → keep p) :
    (∑ y : Evidence ι U C, |jointLaw k keep y - jointLaw k (fun _ => True) y|) ≤
      tiltCost keep (Fintype.card ι) := by
  unfold jointLaw
  rw [signs_reduce]
  have hx := probability_tensor_error
    (X := fun _ : U => ι → Fin (C+1))
    (f := phaseLaw k keep C) (g := phaseLaw k (fun _ => True) C)
    (phaseLaw_nonneg hp k keep) (phaseLaw_nonneg hp k _)
    (phaseLaw_sum hp hc k keep) (phaseLaw_sum hp hc k _) (phase_change hp hc k keep hs)
  refine le_trans (le_of_eq ?_) hx
  congr 2
  exact Subsingleton.elim _ _

end BeyondBox.SiftTuples
