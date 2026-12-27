module

public import BeyondBox.CommonFrequency.Separation
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The gcd cutoff as a signed sum of divisibility restrictions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open ArithmeticFunction

variable {M j l : ℕ}

def divCoeff (G : ℝ) (l : ℕ) : ℂ :=
  ∑ d ∈ l.divisors, (moebius d : ℂ) * below G (l/d)

theorem divCoeff_le (G : ℝ) (l : ℕ) : ‖divCoeff G l‖ ≤ (l.divisors.card : ℝ) := by
  unfold divCoeff
  refine (norm_sum_le _ _).trans ?_
  have h (d : ℕ) (_ : d ∈ l.divisors) :
      ‖(moebius d : ℂ) * below G (l/d)‖ ≤ 1 := by
    rw [norm_mul]
    have hm : ‖(moebius d : ℂ)‖ ≤ 1 := by
      rcases moebius_eq_or d with h|h|h <;> simp [h]
    unfold below
    split
    · simpa using hm
    · simp
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum h

theorem sum_divCoeff (G : ℝ) (j : ℕ) (hj : 0 < j) :
    ∑ l ∈ j.divisors, divCoeff G l = below G j := by
  refine (sum_eq_iff_sum_mul_moebius_eq (f := divCoeff G) (g := below G)).mpr ?_ j hj
  intro n _
  exact Nat.sum_divisorsAntidiagonal fun d u => (moebius d : ℂ) * below G u

theorem divisor_expand (G : ℝ) (hj : j ∈ segmentN M) (l : ℕ) :
    below G (j.gcd l) = ∑ d ∈ segmentN M,
      if d ∣ j ∧ d ∣ l then divCoeff G d else 0 := by
  obtain ⟨hj',hjM⟩ := mem_Icc.mp hj
  have hp := Nat.gcd_pos_of_pos_left l hj'
  rw [← sum_divCoeff G _ hp,← sum_filter]
  congr 1
  ext d
  rw [Nat.mem_divisors,mem_filter,segmentN,mem_Icc,Nat.dvd_gcd_iff]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hj',(Nat.le_of_dvd hj' h.1.1).trans hjM⟩,
    h.1⟩,fun h => ⟨h.2,hp.ne'⟩⟩

def cutPhase (k : ZMod (period M)) (d j : ℕ) : ℂ :=
  if d ∣ j then char (-k * (j : ZMod (period M))) else 0

theorem cutPhase_norm (k : ZMod (period M)) (d j : ℕ) :
    ‖cutPhase k d j‖ = if d ∣ j then (1 : ℝ) else 0 := by
  unfold cutPhase
  split <;> simp [unit]

theorem combined_filter (D G : ℝ) (hD : 0 ≤ D) (hj : j ∈ segmentN M) (hl : l ∈ segmentN M) :
    apart D j l * below G (j.gcd l) =
    ∑ k : ZMod (period M), ∑ d ∈ segmentN M, (diffCoeff M D k * divCoeff G d) *
      (cutPhase k d j * conj (cutPhase k d l)) := by
  rw [apart_fourier hD (mem_Icc.mp hj).2 (mem_Icc.mp hl).2,divisor_expand G hj,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  by_cases hdj : d ∣ j <;> by_cases hdl : d ∣ l <;> simp [cutPhase,hdj,hdl]
  ring

end BeyondBox.CommonFrequency
