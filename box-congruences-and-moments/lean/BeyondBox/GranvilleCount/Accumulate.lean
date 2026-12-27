module

public import BeyondBox.GranvilleCount.Coprime
public import BeyondBox.GranvilleCount.Progress

/-!
# Accumulating all residue and primitive-vector errors
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

/-- Modulus for either of the restricted cases. Using it in the main case
as well avoids a separate exceptional-prime convention. -/
def modulus (m k : ℕ) := 4 * (m*k)^2

variable {T : ℝ} {m k : ℕ} {F : ℝ → ℕ → ℕ → ℝ} {vol : ℝ → ℕ → ℝ} {ρ : ℕ → ℕ → ℝ}

theorem modulus_bound (ht : 1 ≤ T) (hm : m ∈ below (squareCap T))
    (hk : k ∈ below (squareCap T)) : (modulus m k : ℝ) ≤ 4 * T^(1/25:ℝ) := by
  have h₁ := (mem_below.mp hm).2
  have h₂ := (mem_below.mp hk).2
  have hT := zero_le_one.trans ht
  have hL : 0 ≤ squareCap T := by unfold squareCap; positivity
  have hu := pow_le_pow_left₀ (by positivity) (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) hL) 2
  unfold modulus
  push_cast
  refine mul_le_mul_of_nonneg_left (hu.trans_eq ?_) (by norm_num)
  rw [← sq, ← pow_mul, squareCap, ← Real.rpow_mul_natCast hT]
  norm_num

theorem unary_progress {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ T in atTop, ∀ m ∈ below (squareCap T), ∀ k ∈ below (squareCap T),
      |F T m k - vol T m * ρ m k| ≤ (modulus m k : ℝ) * C) :
    Progress 1 F vol ρ := by
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with T h ht
  intro m hm k hk
  refine (h _ hm _ hk).trans ((mul_le_mul_of_nonneg_right (modulus_bound ht hm hk) hC.le).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by norm_num))
    (by positivity)

theorem heightCap_ge_one (ht : 1 ≤ T) : 1 ≤ heightCap T :=
  Real.one_le_rpow ht (by norm_num)

theorem binary_cost {C : ℝ} (hC : 0 ≤ C) (ht : 1 ≤ T)
    (hm : m ∈ below (squareCap T)) (hk : k ∈ below (squareCap T)) :
    (modulus m k:ℝ)^2 * (C * heightCap T * (2 + Real.log (heightCap T))) +
        8 * heightCap T ≤ (96*C + 8) * T^((2:ℝ)-1/4) := by
  have hT : 0 < T := zero_lt_one.trans_le ht
  have hP := heightCap_ge_one ht
  have hp := zero_le_one.trans hP
  have hlog := Real.log_nonneg hP
  have hl : 2 + Real.log (heightCap T) ≤ 6 * (heightCap T)^(1/4:ℝ) := by
    linarith [Real.log_le_rpow_div hp (by norm_num : (0:ℝ) < 1/4),
      Real.one_le_rpow hP (by norm_num : (0:ℝ) ≤ 1/4)]
  rw [add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1:ℝ)+1/400 ≤ 2-1/4)) (by norm_num))
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (modulus_bound ht hm hk) 2)
    (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity) (by positivity)).trans ?_
  let b : ℝ := 1+1/400
  have he := Real.rpow_le_rpow_of_exponent_le ht
    (by unfold b; norm_num : (1/25:ℝ)*2 + (b + b*(1/4)) ≤ 2-1/4)
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [Real.rpow_add hT, Real.rpow_add hT, Real.rpow_mul hT.le b,
    Real.rpow_mul hT.le (1/25:ℝ), Real.rpow_two]
  unfold b heightCap
  ring

theorem binary_progress {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ T in atTop, ∀ m ∈ below (squareCap T), ∀ k ∈ below (squareCap T),
      |F T m k - vol T m * ρ m k| ≤
        (modulus m k:ℝ)^2 * (C * heightCap T * (2 + Real.log (heightCap T))) +
        8 * heightCap T) :
    Progress 2 F vol ρ := by
  refine ⟨96*C + 8, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with T h ht
  intro m hm k hk
  rw [Nat.cast_ofNat]
  exact (h _ hm _ hk).trans (binary_cost hC ht hm hk)

end BeyondBox.GranvilleCount
