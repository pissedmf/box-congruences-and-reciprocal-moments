module

public import BeyondBox.FieldParameters.Sieve

/-!
# Uniform exponents for the discriminant sieve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

def α : ℝ := 1 / 100
def δ : ℝ := 1 / 500
def σ (θ : ℝ) : ℝ := (1 - θ) / 2000
def γ (θ : ℝ) : ℝ := (1 - θ) / 4
def β (θ : ℝ) : ℝ := (1 + θ) / 2

def P (T : ℝ) : ℝ := T ^ (1 + δ)
def L (T : ℝ) : ℕ := ⌊T ^ α⌋₊
def error (θ T : ℝ) : ℝ := T ^ (2 - σ θ)

theorem gamma_pos {θ : ℝ} (h : θ < 1) : 0 < γ θ := by unfold γ; linarith
theorem gamma_le {θ : ℝ} (h : 0 ≤ θ) : γ θ ≤ 1 := by unfold γ; linarith
theorem beta_pos {θ : ℝ} (h : 0 ≤ θ) : 0 < β θ := by unfold β; linarith
theorem beta_lt {θ : ℝ} (h : θ < 1) : β θ < 1 := by unfold β; linarith

theorem height_one {T : ℝ} (hT : 1 ≤ T) : 1 ≤ P T :=
  Real.one_le_rpow hT (by norm_num [δ])

theorem height_le_error {θ T : ℝ} (hθ : 0 ≤ θ) (hT : 1 ≤ T) : P T ≤ error θ T :=
  Real.rpow_le_rpow_of_exponent_le hT (by unfold σ δ; linarith)

theorem error_nonneg {θ T : ℝ} (hT : 1 ≤ T) : 0 ≤ error θ T := by
  unfold error
  positivity

theorem gain_identity {T θ : ℝ} (hT : 1 ≤ T) :
    T ^ 2 = error θ T * (T ^ δ) ^ γ θ := by
  have hp : 0 < T := zero_lt_one.trans_le hT
  rw [error, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  rw [show 2 - σ θ + δ * γ θ = 2 by unfold σ δ γ; ring, Real.rpow_two]

theorem large_excess_gain {θ T : ℝ} {K : ℕ} (hθ : θ < 1) (hT : 1 ≤ T)
    (hK : L T < K) :
    T ^ 2 * ((K : ℝ) ^ γ θ * (K : ℝ) ^ θ) ≤ error θ T * (K : ℝ) ^ β θ := by
  have hk : T ^ δ ≤ (K : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hT (by norm_num [δ, α] : δ ≤ α)).trans
      (Nat.floor_lt (by positivity : 0 ≤ T ^ α) |>.mp hK).le
  have hp : 0 < (K : ℝ) := lt_of_lt_of_le (by positivity) hk
  rw [gain_identity (θ := θ) hT, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (error_nonneg hT)
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hk
    (gamma_pos hθ).le) (by positivity : 0 ≤ (K : ℝ) ^ γ θ * (K : ℝ) ^ θ)).trans_eq ?_
  rw [← Real.rpow_add hp, ← Real.rpow_add hp]
  congr 1
  unfold γ β
  ring

theorem cusp_gain {θ T : ℝ} {K : ℕ} (hθ : θ < 1) (hT : 1 ≤ T) (hK : 0 < K) :
    T ^ 2 * (K : ℝ) ^ θ * ((K : ℝ) ^ θ / T ^ (2 * δ)) ^ γ θ ≤
      error θ T * (K : ℝ) ^ β θ := by
  have hp : 0 < T := zero_lt_one.trans_le hT
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul hp.le, ← mul_div_assoc, mul_assoc, ← Real.rpow_add (by positivity)]
  rw [show T ^ 2 = T ^ (2:ℝ) by rw [Real.rpow_two],
    mul_div_right_comm, ← Real.rpow_sub hp]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hT ?_)
    (Real.rpow_le_rpow_of_exponent_le hk ?_) (by positivity) (error_nonneg hT)
  · unfold δ γ σ
    linarith
  · have he := mul_le_mul_of_nonneg_right hθ.le (gamma_pos hθ).le
    unfold γ at he
    unfold γ β
    linarith

theorem summed_lattice_gain {θ T : ℝ} (hθ : 0 ≤ θ) (hT : 1 ≤ T) :
    (L T : ℝ) ^ 12 * (P T * (1 + Real.log (P T))) ≤ 2 * error θ T := by
  have hP : 0 < P T := zero_lt_one.trans_le (height_one hT)
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hP (1/2 : ℝ))
  rw [Real.log_rpow hP] at hl
  have he : 1 + Real.log (P T) ≤ 2 * P T ^ (1/2 : ℝ) := by linarith
  calc
    _ ≤ (T ^ α) ^ 12 * (P T * (2 * P T ^ (1/2 : ℝ))) := by
      have h₀ := Real.log_nonneg (height_one hT)
      have hn : (L T : ℝ) ≤ T ^ α := Nat.floor_le (by positivity)
      gcongr
    _ = 2 * ((T ^ α) ^ 12 * (P T * P T ^ (1/2 : ℝ))) := by ring
    _ ≤ _ := by
      have hp : 0 < T := zero_lt_one.trans_le hT
      rw [P, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul hp.le,
        ← Real.rpow_add hp, ← Real.rpow_add hp]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT ?_) (by norm_num)
      unfold α δ σ
      push_cast
      linarith

end BeyondBox.FieldParameters
