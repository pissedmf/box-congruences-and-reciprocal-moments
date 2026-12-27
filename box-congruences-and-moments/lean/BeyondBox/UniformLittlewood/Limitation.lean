module

public import BeyondBox.UniformLittlewood.LogRate
public import BeyondBox.UniformLittlewood.Effective

/-!
# C10. Why the deterministic estimate does not settle the two-prime case
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

open Real Filter

variable {r : ℕ} {X τ ε C : ℝ}

/-- A height window has at most a logarithmic power of available products.
For two primes this gives at most `16 log X`. -/
theorem window_count (s : Finset ℕ) (hr : r.Prime) (hr' : r ∉ s)
    (hX : 1 ≤ X) (hl : 1 ≤ log X) :
    ((available (insert r s : Finset ℕ) X).card:ℝ) ≤ 4*(4*log X)^s.card := by
  let S : Set ℕ := ↑(insert r s)
  let H := Nat.log 2 ⌊X⌋₊ + 1
  have hp := zero_lt_one.trans_le hX
  have ht := zero_lt_one.trans_le hl
  have hN : 0 < ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have hH : ((H+1:ℕ):ℝ) ≤ 4*log X := by
    have hh : 2^Nat.log 2 ⌊X⌋₊ ≤ ⌊X⌋₊ := Nat.pow_log_le_self _ hN.ne'
    have h₂ : (2:ℝ)^Nat.log 2 ⌊X⌋₊ ≤ X :=
      (by exact_mod_cast hh : (2:ℝ)^Nat.log 2 ⌊X⌋₊ ≤ ⌊X⌋₊).trans (Nat.floor_le hp.le)
    have h := log_le_log (by positivity) h₂
    rw [log_pow] at h
    unfold H
    push_cast
    nlinarith [log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 ⌊X⌋₊)]
  have hsub : available S X ⊆ products S ⌊X⌋₊ := by
    intro a ha
    obtain ⟨hi,_,hs⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hi,hs⟩
  have hb : ⌊X⌋₊ ≤ 2^H := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hsum : ∑ n ∈ available S X, n ≤ (H+1)^s.card * (2*⌊X⌋₊) :=
    (sum_le_sum_of_subset hsub).trans (product_mass s hr hr' hb)
  have h₀ : ((available S X).card:ℝ)*(X/2) ≤ ∑ n ∈ available S X, (n:ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ hn => (available_spec hn).2.2.1
  rw [← Nat.cast_sum] at h₀
  have h₁ := h₀.trans (Nat.cast_le.mpr hsum)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at h₁
  have h₂ := h₁.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hH s.card)
    (mul_le_mul_of_nonneg_left (Nat.floor_le hp.le) (by norm_num))
    (by positivity) (by positivity))
  apply le_of_mul_le_mul_right _ hp
  change ((available S X).card:ℝ) * X ≤ _
  linarith

/-- Below a fixed threshold, this upper estimate already requires at least
a square-root supply of products. -/
theorem power_needed {K : ℕ} (hX : 1 ≤ X) (hτ : 1 ≤ τ) (he : 0 < ε) (hC : 0 < C)
    (hk : 0 < K) (h : C/K * X^exponent τ ε < C) : X^((1:ℝ)/2) < K := by
  have h₀ : 1/(2*τ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h₁ : (1:ℝ)/2 ≤ exponent τ ε := by unfold exponent; linarith
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at h
  exact (rpow_le_rpow_of_exponent_le hX h₁).trans_lt (lt_of_mul_lt_mul_left h hC.le)

/-- The numerical bound stays above its leading constant for every fixed finite set. -/
theorem finite_supply (s : Finset ℕ) (hr : r.Prime) (hr' : r ∉ s)
    (hτ : 1 ≤ τ) (he : 0 < ε) (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop, (available (insert r s : Finset ℕ) X).Nonempty →
      C ≤ C / (available (insert r s : Finset ℕ) X).card * X^exponent τ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (s.card:ℝ) (by norm_num : (0:ℝ) < 1/2)).bound
    (by positivity : (0:ℝ) < 1/(4*4^s.card))
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1),h] with X hX hl hb
  intro hK
  have h₀ := zero_lt_one.trans_le hX
  have h₁ := zero_lt_one.trans_le hl
  rw [rpow_natCast,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,one_mul,
    le_div_iff₀ (by positivity)] at hb
  by_contra! hbad
  have hh := (power_needed hX hτ he hC (card_pos.mpr hK) hbad).trans_le
    (window_count s hr hr' hX hl)
  rw [mul_pow] at hh
  linarith

/-- The estimate over all shifts needs a metric exception. At zero the target
one half stays out of range for every cost below one half. -/
theorem zero_exception (S : Set ℕ) {Q : ℝ} (hQ : 1 ≤ Q) : 1/2 ≤ Worst S Q 0 := by
  refine le_trans ?_ (U_le_Worst (γ := 1/2) hQ)
  apply U_lower hQ
  intro n hn hnQ
  have hs : (smoothPart S n:ℝ) ≤ Q :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hn (smoothPart_dvd hn))).trans hnQ
  have hp : (0:ℝ) < smoothPart S n := by exact_mod_cast smoothPart_pos hn
  have hw : 1 ≤ Q * weight S n := by
    rw [weight,← div_eq_mul_inv]
    exact (one_le_div hp).mpr hs
  rw [mul_zero,zero_sub,AddCircle.coe_neg,norm_neg,
    AddCircle.norm_half_period_eq,abs_one]
  exact le_mul_of_one_le_left (by norm_num) hw

end BeyondBox.UniformLittlewood
