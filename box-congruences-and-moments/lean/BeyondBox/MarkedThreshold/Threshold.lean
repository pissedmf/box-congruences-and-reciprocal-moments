module

public import BeyondBox.MarkedThreshold.Progressions
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Eventual thresholds chosen after the literature constants
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedThreshold

open BeyondBox.MarkedComparison Real

open Filter

/-- A polynomial in log T contributes arbitrarily little compared with T. -/
private theorem eventually_log (A B : ℝ) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop, A * (log T)^k + B ≤ T := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ) < 1)).const_mul_left A
  filter_upwards [h.def (by norm_num : (0:ℝ) < 1/2), eventually_ge_atTop (2*B),
    eventually_ge_atTop (0:ℝ)] with T ht hB hT
  simp only [Real.rpow_natCast, Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg hT] at ht
  linarith [le_abs_self (A * (log T)^k)]

variable {s : ℤ} {θ κ T : ℝ} {p c d : ℕ} {H : PrimeOffer s θ κ (2*p+2)}
  {B : ProgressionOffer (p+6)}

def power (H : PrimeOffer s θ κ (2*p+2)) (d : ℕ) := d * H.B + 2 * p + 1

structure Ready (H : PrimeOffer s θ κ (2*p+2)) (B : ProgressionOffer (p+6))
    (c d : ℕ) (T : ℝ) : Prop where
  large : 256 ≤ T
  shift : (s.natAbs:ℝ) ≤ T
  threshold : H.threshold ≤ T
  k : ((H.k+1:ℕ):ℝ) ≤ T
  constant : H.constant ≤ T
  base : (B.threshold:ℝ) ≤ T
  error : B.constant ≤ T
  width : (power H d + 1:ℝ)*log T ≤ T
  order : 2 * (p+8:ℝ) * log T + 1 ≤ T
  start : (max H.C 0 * (d:ℝ)) * log T ≤ T
  tags : 8 * (c:ℝ) * (4 * d * log T)^(H.k+1) ≤ T

theorem eventually_ready (H : PrimeOffer s θ κ (2*p+2)) (B : ProgressionOffer (p+6))
    (c d : ℕ) : ∀ᶠ T : ℝ in atTop, Ready H B c d T := by
  filter_upwards [eventually_ge_atTop (256:ℝ),eventually_ge_atTop (s.natAbs:ℝ),
    eventually_ge_atTop H.threshold,eventually_ge_atTop ((H.k+1:ℕ):ℝ),
    eventually_ge_atTop H.constant,eventually_ge_atTop (B.threshold:ℝ),
    eventually_ge_atTop B.constant,eventually_log (power H d + 1:ℝ) 0 1,
    eventually_log (2 * (p+8:ℝ)) 1 1, eventually_log (max H.C 0 * (d:ℝ)) 0 1,
    eventually_log (8 * (c:ℝ) * (4 * d)^(H.k+1)) 0 (H.k+1)]
    with T h₀ hs ht hk hc hb he hw hj hv hz
  exact ⟨h₀,hs,ht,hk,hc,hb,he,by simpa using hw,by simpa using hj,
    by simpa using hv,by simpa only [mul_pow,← mul_assoc,add_zero] using hz⟩

namespace Ready

variable (h : Ready H B c d T)

include h in
theorem two : 2 ≤ T := by linarith [h.large]

include h in
theorem pos : 0 < T := by linarith [h.large]

include h in
theorem one : 1 ≤ T := by linarith [h.large]

include h in
theorem cutoff : T^(d*H.B) ≤ (cutoffSize T (power H d):ℝ) :=
  (pow_le_pow_right₀ h.one (show d*H.B ≤ power H d by unfold power; omega)).trans
    (cutoffSize_bounds h.two _).1

include h in
theorem squared : (T^p)^2 ≤ (cutoffSize T (power H d):ℝ) := by
  rw [← pow_mul]
  exact (pow_le_pow_right₀ h.one (show p*2 ≤ power H d by unfold power; omega)).trans
    (cutoffSize_bounds h.two _).1

include h in
theorem width_lower : T ≤ (cutoffSize T (power H d):ℝ) :=
  (le_self_pow₀ h.one (by unfold power; omega : power H d ≠ 0)).trans
    (cutoffSize_bounds h.two _).1

include h in
theorem level : 1 < (cutoffSize T (power H d)) ^ sieveOrder T p := by
  have hw : 1 < cutoffSize T (power H d) := by
    exact_mod_cast (lt_of_lt_of_le (by linarith [h.two] : (1:ℝ) < T) h.width_lower)
  exact one_lt_pow₀ hw (by unfold sieveOrder; omega)

include h in
theorem level_log : log ((cutoffSize T (power H d)) ^ sieveOrder T p : ℕ) ≤ T^2 :=
  distribution_level (cutoffSize_log h.two h.width) (sieveOrder_bounds h.two h.order).2

end Ready

end BeyondBox.MarkedThreshold
