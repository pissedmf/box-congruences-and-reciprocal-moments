module

public import BeyondBox.CommonFrequency.Lifts

/-!
# Cancellation of the geometric scales in the two packet inequalities
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q g r K H U M Q : ℕ} {D : ℝ}

theorem scale_short (hr : 0 < r) (hrK : r ≤ K)
    (hscale : (H:ℝ)^2*K ≤ D*q*r^2) : (H:ℝ)^2 ≤ D*q*r := by
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc _ (r:ℝ),← sq]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrK) (sq_nonneg _)).trans hscale

theorem scale_class (hd : Loss q D) (hr : 0 < r) (hrK : r ≤ K) (hK : K ≤ H)
    (hscale : (H:ℝ)^2*K ≤ D*q*r^2)
    (hg : g ∈ q.divisors) (z : ℕ) :
    let U := offset g z H
    let M := K/g
    let Q := q/g
    (H:ℝ)*U*M ≤ 2*D*Q*r^2 ∧ ((H:ℝ)*U)^3*M ≤ 8*D^3*Q^3*r^4 := by
  intro U M Q
  have hp := Nat.pos_of_mem_divisors hg
  have hQ : q = g*Q := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)).symm
  have he : (q:ℝ) = g*Q := by exact_mod_cast hQ
  have hp' : (0:ℝ) < g := by exact_mod_cast hp
  have hn := hd.nn
  have h : (g:ℝ)*(U*M) ≤ 2*H*K := by exact_mod_cast shifted_product hp hK z
  have h₁ : (H:ℝ)*U*M ≤ 2*D*Q*r^2 := by
    apply le_of_mul_le_mul_left _ hp'
    rw [he] at hscale
    linarith only [hscale,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg H)]
  refine ⟨h₁,?_⟩
  by_cases hM : M = 0
  · rw [hM,Nat.cast_zero,mul_zero]
    positivity
  have hgH : g ≤ H := (le_of_not_gt fun h => hM (Nat.div_eq_of_lt h)).trans hK
  have hU : (g:ℝ)*U ≤ 2*H := by
    exact_mod_cast (offset_bounds hp z H).1.trans (show H+g ≤ 2*H by omega)
  have h₂ : (H:ℝ)*U ≤ 2*D*Q*r := by
    apply le_of_mul_le_mul_left _ hp'
    have hh := scale_short hr hrK hscale
    rw [he] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg H)]
  convert mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ 2) h₁
    (by positivity) (by positivity) using 1 <;> ring

theorem mixed_cost (hd : 0 ≤ D) (h : (H:ℝ)*U*M ≤ 2*D*Q*r^2)
    (h' : ((H:ℝ)*U)^3*M ≤ 8*D^3*Q^3*r^4) (q A : ℕ) :
    4*D^2*H*((20*D^5*Q*U*M)*A +
      Real.sqrt (H*(64*D^4*U^2)*(20*D^5*Q*U*M)*q*A)) ≤
      512*D^8*Q^2*r^2*(A + Real.sqrt (q*(A:ℝ))) := by
  rw [mul_add,mul_add]
  refine add_le_add ?_ ?_
  · have h₁ := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 80*D^7*Q*A by positivity)
    linarith only [h₁,show (0:ℝ) ≤ D^8*Q^2*r^2*A by positivity]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow (_*(r:ℝ)^2),Real.sq_sqrt (by positivity)]
    have ht := mul_le_mul_of_nonneg_right h'
      (show (0:ℝ) ≤ 20480*D^13*Q*q*A by positivity)
    linarith only [ht,show (0:ℝ) ≤ D^16*Q^4*r^4*q*A by positivity]

end BeyondBox.CommonFrequency
