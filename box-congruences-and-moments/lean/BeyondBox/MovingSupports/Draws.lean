module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.Pi

/-!
# Independent draws and a lower bound for a repeated residue class
-/

@[expose] public section


noncomputable section

open Finset
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

/-- Real indicator of an event. -/
def bit (H : Prop) : ℝ := if H then 1 else 0

@[simp] theorem bit_of {H : Prop} (h : H) : bit H = 1 := ite_eq_left h
@[simp] theorem bit_of_not {H : Prop} (h : ¬ H) : bit H = 0 := ite_eq_right h
theorem bit_nn (H : Prop) : 0 ≤ bit H := by unfold bit; split <;> norm_num
theorem bit_le (H : Prop) : bit H ≤ 1 := by unfold bit; split <;> norm_num

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]

omit [Fintype A] in
theorem bit_sum (S : Finset A) (Q : A → Prop) [DecidablePred Q] :
    (∑ x ∈ S, bit (Q x)) = ((S.filter Q).card : ℝ) := by
  have he : (∑ x ∈ S, bit (Q x)) = ∑ x ∈ S, (if Q x then (1:ℝ) else 0) := by
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h : Q x <;> simp [bit,h]
  rw [he,← sum_filter]
  simp

theorem bit_mean (Q : A → Prop) [DecidablePred Q] :
    (𝔼 x, bit (Q x)) = ((univ.filter Q).card : ℝ) / Fintype.card A := by
  rw [Fintype.expect_eq_sum_div_card, bit_sum]

variable [Nonempty A]

/-- Resampling a specified coordinate preserves the uniform law. -/
theorem resample (F : (I → A) → ℝ) (i : I) :
    (𝔼 t : I → A, 𝔼 x : A, F (Function.update t i x)) = 𝔼 t, F t := by
  let swap (z : (I → A) × A) := (Function.update z.1 i z.2, z.1 i)
  have hi : Function.Involutive swap := by
    rintro ⟨t,x⟩
    simp [swap]
  calc
    _ = 𝔼 z : (I → A) × A, F (swap z).1 := by
      rw [← univ_product_univ, expect_product]
    _ = 𝔼 z : (I → A) × A, F z.1 :=
      Fintype.expect_equiv (Equiv.mk swap swap hi hi) _ _ (fun _ ↦ rfl)
    _ = _ := by rw [← univ_product_univ, expect_product]; simp

/-- For independent uniform draws, a lower bound on the single-draw
probability yields a lower bound for the event of at least one hit. -/
theorem hit_bound (S : Finset I) (Q : A → Prop) {a : ℝ}
    (_ha : 0 ≤ a) (hq : a ≤ 𝔼 x, bit (Q x)) (hs : (S.card : ℝ) * a ≤ 1) :
    S.card * a / 2 ≤ 𝔼 t : I → A, bit (∃ i ∈ S, Q (t i)) := by
  let hit (t : I → A) := ∃ i ∈ S, Q (t i)
  let unique (i : I) (t : I → A) := Q (t i) ∧ ∀ j ∈ S, Q (t j) → i = j
  have hrow (i : I) : a * (1 - 𝔼 t, bit (hit t)) ≤ 𝔼 t, bit (unique i t) := by
    rw [← resample (fun t ↦ bit (unique i t)) i, ← Fintype.expect_const (ι := I → A) (1 : ℝ),
      ← expect_sub_distrib, mul_expect]
    refine expect_le_expect fun t _ ↦ ?_
    by_cases ht : hit t
    · rw [bit_of ht, sub_self, mul_zero]
      exact expect_nonneg fun _ _ ↦ bit_nn _
    rw [bit_of_not ht, sub_zero, mul_one]
    refine hq.trans (expect_le_expect fun x _ ↦ ?_)
    by_cases hx : Q x
    · have he : unique i (Function.update t i x) := by
        refine ⟨by simpa using hx, fun j hj hj' ↦ ?_⟩
        by_contra hne
        rw [Function.update_of_ne (Ne.symm hne)] at hj'
        exact ht ⟨j,hj,hj'⟩
      rw [bit_of he]; exact bit_le _
    rw [bit_of_not hx]
    exact bit_nn _
  have hsum (t : I → A) : (∑ i ∈ S, bit (unique i t)) ≤ bit (hit t) := by
    by_cases ht : hit t
    · rw [bit_of ht]
      obtain ⟨j,hj,hj'⟩ := ht
      rw [sum_eq_single_of_mem (f := fun i ↦ bit (unique i t)) j hj (fun i _ hne ↦ bit_of_not
        (fun h : unique i t ↦ hne (h.2 j hj hj')))]
      exact bit_le _
    rw [sum_eq_zero (f := fun i ↦ bit (unique i t)) (fun i hi ↦ bit_of_not (fun h : unique i t ↦ ht ⟨i,hi,h.1⟩))]
    exact bit_nn _
  let t := 𝔼 z, bit (hit z)
  have hmain : (S.card : ℝ) * a * (1 - t) ≤ t := by
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (fun i _ ↦ hrow i)).trans ?_
    rw [← expect_sum_comm]
    exact expect_le_expect fun z _ ↦ hsum z
  have ht : 0 ≤ t := expect_nonneg fun _ _ ↦ bit_nn _
  change _ ≤ t
  nlinarith [mul_le_mul_of_nonneg_right hs ht]

end BeyondBox.MovingSupports

end

/-!
## Counting repeated classes in two independent blocks
-/


noncomputable section

open Finset
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {I A : Type} [Fintype A] [Fintype I] [DecidableEq I]

/-- Only distinct points are charged, even when sampling with replacement. -/
def large (R : A → A → Prop) (a : ℝ) (x : A) := a ≤ 𝔼 y, bit (R x y)

def marked (S T : Finset I) (R : A → A → Prop) (t : I → A) :=
  S.filter fun i ↦ ∃ j ∈ T, R (t i) (t j)

variable [Nonempty A]

theorem marked_lower (S T : Finset I) (hd : Disjoint S T) (R : A → A → Prop)
    {a : ℝ} (ha : 0 ≤ a) (ht : (T.card : ℝ)*a ≤ 1) :
    S.card * (T.card*a/2) * (𝔼 x, bit (large R a x)) ≤
      𝔼 t : I → A, ((marked S T R t).card : ℝ) := by
  have hi (i : I) (h : i ∈ S) :
      (T.card*a/2) * (𝔼 x, bit (large R a x)) ≤
        𝔼 t : I → A, bit (∃ j ∈ T, R (t i) (t j)) := by
    rw [← resample (fun t ↦ bit (∃ j ∈ T, R (t i) (t j))) i,
      expect_comm, mul_expect]
    refine expect_le_expect fun x _ ↦ ?_
    by_cases hx : large R a x
    · rw [bit_of hx,mul_one]
      refine (hit_bound T (R x) ha hx ht).trans ?_
      refine expect_le_expect fun t _ ↦ ?_
      have he : (∃ j ∈ T, R ((Function.update t i x) i) ((Function.update t i x) j)) ↔
          ∃ j ∈ T, R x (t j) := by
        rw [Function.update_self]
        exact exists_congr fun j ↦ and_congr_right fun hj ↦ by
          rw [Function.update_of_ne (show j ≠ i from
            fun e ↦ disjoint_left.mp hd h (e ▸ hj))]
      exact (congrArg bit (propext he)).symm.le
    rw [bit_of_not hx,mul_zero]
    exact expect_nonneg fun _ _ ↦ bit_nn _
  have hh := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul,← expect_sum_comm,← mul_assoc] at hh
  simpa only [marked,bit_sum] using hh

omit [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] in
theorem marked_pair_bound (S T : Finset I) (R : A → A → Prop) (t : I → A) :
    ((marked S T R t).card : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ T, bit (R (t i) (t j)) := by
  rw [marked,← bit_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases h : ∃ j ∈ T, R (t i) (t j)
  · rw [bit_of h]
    obtain ⟨j,hj,hj'⟩ := h
    exact (bit_of hj').symm.le.trans
      (single_le_sum (f := fun j ↦ bit (R (t i) (t j))) (fun _ _ ↦ bit_nn _) hj)
  rw [bit_of_not h]
  exact sum_nonneg fun _ _ ↦ bit_nn _

end BeyondBox.MovingSupports

end
