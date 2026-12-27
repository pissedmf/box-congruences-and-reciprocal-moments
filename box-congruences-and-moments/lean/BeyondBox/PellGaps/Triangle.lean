module

public import BeyondBox.PellGaps.Kernel
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Triangularity of the signed divisor allocations
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def entry (d e : ℕ) : ℤ := if e ∣ d then μ (d/e) else 0

def choiceSign (S : Finset ℕ) (d : ℕ) : ℤ := if d ∈ S then 1 else -1

def weight (D S : Finset ℕ) (e : ℕ) : ℤ := ∑ d ∈ D, choiceSign S d * entry d e

def offset (D S : Finset ℕ) (z : ℝ) :=
  ∑ e ∈ D, (weight D S e : ℝ) * kernel z e

theorem weight_le (D S : Finset ℕ) (e : ℕ) : |weight D S e| ≤ D.card := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (d : ℕ) (_hd : d ∈ D) : |choiceSign S d * entry d e| ≤ 1 := by
    rw [abs_mul]
    have hs : |choiceSign S d| = 1 := by unfold choiceSign; split <;> simp
    rw [hs, one_mul, entry]
    split
    · exact abs_moebius_le_one
    · simp
  simpa using sum_le_sum h

variable {D S T : Finset ℕ} {z : ℝ}

theorem weight_ne (hD : ∀ d ∈ D, 0 < d) (hS : S ⊆ D) (hT : T ⊆ D) (hne : S ≠ T) :
    ∃ j ∈ D, weight D S j - weight D T j ≠ 0 := by
  let I := D.filter fun d ↦ choiceSign S d ≠ choiceSign T d
  have hI : I.Nonempty := by
    have h : ∃ d ∈ D, choiceSign S d ≠ choiceSign T d := by
      by_contra! hh
      apply hne
      ext d
      constructor
      · intro hs
        by_contra ht
        have := hh d (hS hs)
        simp [choiceSign,hs,ht] at this
      · intro ht
        by_contra hs
        have := hh d (hT ht)
        simp [choiceSign,hs,ht] at this
    obtain ⟨e,he,hc'⟩ := h; exact ⟨e,mem_filter.mpr ⟨he,hc'⟩⟩
  obtain ⟨j,hj,hmax⟩ := I.exists_max_image id hI
  obtain ⟨hjD,hj'⟩ := mem_filter.mp hj
  refine ⟨j,hjD,sub_ne_zero.mpr ?_⟩
  have htail : ∑ d ∈ D.erase j, choiceSign S d * entry d j =
      ∑ d ∈ D.erase j, choiceSign T d * entry d j := by
    refine sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hneq,hdD⟩ := mem_erase.mp hd
    by_cases hdv : j ∣ d
    · have hsame : choiceSign S d = choiceSign T d := by
        by_contra h
        have hle : d ≤ j := hmax _ (mem_filter.mpr ⟨hdD,h⟩)
        exact hneq (le_antisymm hle (Nat.le_of_dvd (hD d hdD) hdv))
      rw [hsame]
    · simp [entry,hdv]
  have hd : entry j j = 1 := by simp [entry, Nat.div_self (hD j hjD)]
  unfold weight
  rw [← add_sum_erase D _ hjD, ← add_sum_erase D (fun d ↦ choiceSign T d * entry d j) hjD,
    htail, hd, mul_one, mul_one]
  exact fun he ↦ hj' (add_right_cancel he)

theorem offset_bound (hD : ∀ d ∈ D, 0 < d) (hz : 0 < z) (hz' : z ≤ 1/2)
    (S : Finset ℕ) : |offset D S z| ≤ 4 * (D.card : ℝ)^2 * z :=
  kernel_sum_bound hD hz hz' fun e _ ↦ weight_le D S e

theorem offset_ne (hD : ∀ d ∈ D, 0 < d) (hz : 0 < z) (hz' : z ≤ 1/2)
    (hsmall : 8 * (D.card : ℝ)^2 * z < 1)
    (hS : S ⊆ D) (hT : T ⊆ D) (hne : S ≠ T) : offset D S z ≠ offset D T z := by
  have hc (e : ℕ) (_he : e ∈ D) : |weight D S e - weight D T e| ≤ 2 * (D.card : ℤ) :=
    (abs_sub _ _).trans (by linarith [weight_le D S e,weight_le D T e])
  have h := kernel_sum_ne hD hz hz' hsmall hc (weight_ne hD hS hT hne)
  simp only [Int.cast_sub, sub_mul, sum_sub_distrib, ne_eq, sub_eq_zero] at h
  exact h

theorem offset_eq {f : ℕ → ℝ} (hf : ∀ d ∈ D, f d = ∑ e ∈ D, (entry d e : ℝ) * kernel z e)
    (S : Finset ℕ) :
    ∑ d ∈ D, (choiceSign S d : ℝ) * f d = offset D S z := by
  have h := sum_congr (s₁ := D) (s₂ := D) rfl
    (fun d hd ↦ congrArg (fun x : ℝ ↦ (choiceSign S d : ℝ) * x) (hf d hd))
  simp only [mul_sum, ← mul_assoc] at h
  rw [h, sum_comm]
  simp only [offset, weight, Int.cast_sum, Int.cast_mul, sum_mul]

end BeyondBox.PellGaps
