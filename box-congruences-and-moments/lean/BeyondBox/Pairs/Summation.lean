module

public import BeyondBox.Pairs.Poisson
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Partial summation on a finite set of logarithms
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open MeasureTheory

namespace PrimeSum

variable {U V z D : ℝ} {s : Finset ℕ}

def tail (s : Finset ℕ) (t : ℝ) := mass (s.filter (fun p : ℕ => t ≤ log p))

def oscillate (s : Finset ℕ) (z : ℝ) := ∑ p ∈ s, (p:ℝ)⁻¹ * cos (z*log p)

def slope (z t : ℝ) := -sin (z*t) * z

theorem cosine (z t : ℝ) : HasDerivAt (fun x => cos (z*x)) (slope z t) t := by
  simpa [slope] using ((hasDerivAt_id' t).const_mul z).cos

theorem summation (hs : ∀ p ∈ s, log p ∈ Set.Icc U V) (z : ℝ) :
    IntervalIntegrable (fun t => tail s t * slope z t) volume U V ∧
    oscillate s z = mass s * cos (z*U) + ∫ t in U..V, tail s t * slope z t := by
  let f (p : ℕ) := {t : ℝ | t ≤ log p}.indicator (fun t => (p:ℝ)⁻¹ * slope z t)
  have hc : Continuous (slope z) := by unfold slope; fun_prop
  have hi (p : ℕ) (_hp : p ∈ s) : IntervalIntegrable (f p) volume U V := by
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp
      ((continuous_const.mul hc).intervalIntegrable _ _)).indicator measurableSet_Iic
  have he (t : ℝ) : tail s t * slope z t = ∑ p ∈ s, f p t := by
    rw [tail,mass,sum_mul,sum_filter]
    exact sum_congr rfl fun _ _ => rfl
  simp_rw [he]
  constructor
  · convert IntervalIntegrable.sum s hi using 1
    ext t; exact (Finset.sum_apply t s f).symm
  rw [intervalIntegral.integral_finsetSum hi,mass,sum_mul,← sum_add_distrib,oscillate]
  apply sum_congr rfl
  intro p hp
  unfold f
  rw [intervalIntegral.integral_indicator (hs p hp),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => cosine z t) (hc.intervalIntegrable _ _)]
  ring

end PrimeSum

end BeyondBox.Pairs
