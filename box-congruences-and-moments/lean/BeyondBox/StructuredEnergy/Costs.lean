module

public import BeyondBox.StructuredEnergy.Surface
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform constants for the two square-root losses
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

def planeFactor (d k M : ℝ) := M + (2*d)^3 + (2*d)*k*Real.sqrt M + 2*d

def surfaceFactor (d k M : ℝ) :=
  d * (planeFactor d k M + 1) + Real.sqrt (d * d^2 * (2 + k^4*M))

theorem plane_scale {n d k M T : ℝ} (hn : 1 ≤ n) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hm : 0 ≤ M) (ht : 1 ≤ T) :
    M*T + (2*d)^3 + (2*d)*Real.sqrt (k^2*n*(M*T)) ≤
      planeFactor d k M*T*Real.sqrt n := by
  have hx := Real.one_le_sqrt.mpr hn
  have hs := Real.sqrt_le_self_iff.mpr (Or.inr ht)
  have ht' := zero_le_one.trans ht
  have hn' := zero_le_one.trans hn
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hk,
    Real.sqrt_mul hm]
  have hc : 1 ≤ T * Real.sqrt n := one_le_mul_of_one_le_of_one_le ht hx
  calc
    _ ≤ M*T*Real.sqrt n + (2*d)^3*(T*Real.sqrt n) +
        (2*d)*(k*Real.sqrt n*(Real.sqrt M*T)) := by
      exact add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) hx)
        (le_mul_of_one_le_right (by positivity) hc)) (by gcongr)
    _ ≤ _ := by
      unfold planeFactor
      linarith [show 0 ≤ 2*d*T*Real.sqrt n by positivity]

theorem surface_scale {n d k M T b : ℝ} (hn : 1 ≤ n) (hd : 0 ≤ d) (_hk : 0 ≤ k)
    (hm : 0 ≤ M) (ht : 1 ≤ T) (_hb : 0 ≤ b) (hb' : b ≤ d^2) :
    n*(d*(planeFactor d k M*T*Real.sqrt n)+d) +
      Real.sqrt (n*d*(b*(2*n^2+(k^4*M)*T*n^2))) ≤
        surfaceFactor d k M * n*T*Real.sqrt n := by
  have hx := Real.one_le_sqrt.mpr hn
  have ht' := zero_le_one.trans ht
  have hn' := zero_le_one.trans hn
  have hc : 1 ≤ T * Real.sqrt n := one_le_mul_of_one_le_of_one_le ht hx
  have h1 : d ≤ d * (T * Real.sqrt n) := le_mul_of_one_le_right hd hc
  have h2 : 2*n^2 + (k^4*M)*T*n^2 ≤ (2+k^4*M)*T^2*n^2 := by
    have hts : T ≤ T^2 := by nlinarith
    have h0 := mul_le_mul_of_nonneg_left hts (show 0 ≤ k^4*M by positivity)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h3 : Real.sqrt (n*d*(b*(2*n^2+(k^4*M)*T*n^2))) ≤
      Real.sqrt (d*d^2*(2+k^4*M)) * n*T*Real.sqrt n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hn']
    exact (show n*d*(b*(2*n^2+(k^4*M)*T*n^2)) ≤
      n*d*(d^2*((2+k^4*M)*T^2*n^2)) by gcongr).trans_eq (by ring)
  unfold surfaceFactor
  linarith [mul_le_mul_of_nonneg_left h1 hn']

theorem scale_root {n ε : ℝ} (hn : 0 < n) :
    n^ε * Real.sqrt n = n^(1/2 + ε) ∧ n*n^ε*Real.sqrt n = n^(3/2 + ε) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn, show (3:ℝ)/2+ε = 1+(ε+1/2) by ring,
    Real.rpow_add hn 1, Real.rpow_one]
  constructor
  · rw [add_comm]
  · rw [mul_assoc, ← Real.rpow_add hn]

end BeyondBox.StructuredEnergy
