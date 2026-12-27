module

public import BeyondBox.GranvilleCount.Count

/-!
# A common real scale and the two volume transfers
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

/-- Scale for the real body at trial square part `m`. -/
def radius (T : ℝ) (m n : ℕ) := T * (m:ℝ)^((2:ℝ)/n)

variable {n m j : ℕ} {T C V : ℝ} {vol : ℝ → ℕ → ℝ}

theorem radius_pos (hT : 0 < T) (hm : 0 < m) (n : ℕ) :
    0 < radius T m n := by unfold radius; positivity

theorem radius_pow (T : ℝ) (m j n : ℕ) :
    radius T m n ^ j = T^j * (m:ℝ)^exponent j n := by
  rw [radius, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), exponent,
    show (2:ℝ)/n * j = 2*j/n by ring]

theorem radius_degree (hn : 0 < n) (T : ℝ) (m : ℕ) :
    radius T m n ^ n = T^n * (m:ℝ)^2 := by
  have h : (n:ℝ) ≠ 0 := by positivity
  rw [radius, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    div_mul_cancel₀ _ h, Real.rpow_two]

theorem radius_large (hT : 1 ≤ T) (hm : 0 < m) (n : ℕ) : T ≤ radius T m n :=
  le_mul_of_one_le_right (zero_le_one.trans hT)
    (Real.one_le_rpow (by exact_mod_cast hm) (by positivity))

theorem room (hn : 3 ≤ n) (hT : 1 ≤ T) (hm : 0 < m) (ht : (m:ℝ) ≤ innerCap T) :
    T^(1/1200:ℝ) ≤ heightCap T / radius T m n := by
  have hT' := zero_lt_one.trans_le hT
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 2/(n:ℝ) ≤ 2/3 := by gcongr
  rw [le_div_iff₀ (radius_pos hT' hm n), radius]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (by positivity) ht (show 0 ≤ 2/(n:ℝ) by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le
        (show 1 ≤ innerCap T from Real.one_le_rpow hT (by norm_num)) h₂)) hT'.le)
      (by positivity)).trans_eq ?_
  rw [heightCap, innerCap, ← Real.rpow_mul hT'.le, ← mul_assoc, ← Real.rpow_add_one hT'.ne',
    ← Real.rpow_add hT']
  norm_num

/-- A uniform `O(1)` endpoint error for the two rays gives the required
estimate in dimension one. A bounded central interval can be absorbed. -/
theorem unary_volume (hC : 0 < C)
    (h : ∀ᶠ T in atTop, ∀ m : ℕ, 0 < m →
      |vol T m| ≤ C * radius T m n ∧
      ((m:ℝ) ≤ innerCap T → |vol T m - V * radius T m n| ≤ C)) :
    VolumeEstimate 1 (exponent 1 n) V vol := by
  refine ⟨1,C,zero_lt_one,hC,?_⟩
  filter_upwards [h] with T h
  intro m hm
  have he : radius T m n = T^1 * (m:ℝ)^exponent 1 n := by
    simp [radius, exponent]
  obtain ⟨h₁,h₂⟩ := h m hm
  rw [he] at h₁ h₂
  rw [mul_assoc]
  refine ⟨h₁, fun ht ↦ ?_⟩
  rw [mul_assoc V, Nat.cast_one, sub_self, Real.rpow_zero, mul_one]
  exact (h₂ ht).trans (le_mul_of_one_le_right hC.le
    (Real.one_le_rpow (by exact_mod_cast hm) (by unfold exponent; positivity)))

/-- Homogeneity and any `1/B` tail for the rescaled binary area suffice.
The degree gap easily exceeds this requirement. -/
theorem binary_volume (hn : 3 ≤ n) (hC : 0 < C) {area : ℝ → ℝ}
    (ha : ∀ B : ℝ, 0 < B → |area B| ≤ C)
    (htail : ∀ B : ℝ, 1 ≤ B → |area B - V| ≤ C / B)
    (hscale : ∀ T : ℝ, 1 ≤ T → ∀ m : ℕ, 0 < m →
      vol T m = radius T m n ^ 2 * area (heightCap T / radius T m n)) :
    VolumeEstimate 2 (exponent 2 n) V vol := by
  refine ⟨1/1200,C,by norm_num,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  intro m hm
  have ht := zero_lt_one.trans_le hT
  have hu := radius_pos ht hm n
  have hp : 0 < heightCap T := by unfold heightCap; positivity
  rw [hscale T hT m hm]
  constructor
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (ha _ (div_pos hp hu)) (sq_nonneg _)).trans_eq ?_
    rw [radius_pow]
    ring
  · intro hm'
    have hroom := room hn hT hm hm'
    have hb := (Real.one_le_rpow hT (by norm_num : (0:ℝ) ≤ 1/1200)).trans hroom
    have hs := (htail _ hb).trans (div_le_div_of_nonneg_left hC.le (by positivity) hroom)
    rw [show V * T^2 * (m:ℝ)^exponent 2 n = radius T m n ^ 2 * V by rw [radius_pow]; ring,
      ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
    rw [radius_pow, Real.rpow_sub ht, Real.rpow_natCast]
    ring

end BeyondBox.GranvilleCount
