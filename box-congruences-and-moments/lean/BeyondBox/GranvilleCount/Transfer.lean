module

public import BeyondBox.GranvilleCount.Convergence
public import BeyondBox.GranvilleCount.Finite

/-!
# Uniform transfer from the real volumes to the series
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped ArithmeticFunction.Moebius

def squareCap (T : ℝ) := T^(1/100:ℝ)

def innerCap (T : ℝ) := T^(1/400:ℝ)

def heightCap (T : ℝ) := T^(1 + 1/400:ℝ)

theorem inner_le_square {T : ℝ} (hT : 1 ≤ T) : innerCap T ≤ squareCap T :=
  Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

/-- The two real inequalities needed, independently of local probabilities. -/
def VolumeEstimate (j : ℕ) (w V : ℝ) (vol : ℝ → ℕ → ℝ) : Prop :=
  ∃ β B : ℝ, 0 < β ∧ 0 < B ∧ ∀ᶠ T in atTop, ∀ d : ℕ, 0 < d →
    |vol T d| ≤ B * T^j * (d:ℝ)^w ∧
    ((d:ℝ) ≤ innerCap T → |vol T d - V * T^j * (d:ℝ)^w| ≤
      B * T^((j:ℝ)-β) * (d:ℝ)^w)

def clipped (vol : ℝ → ℕ → ℝ) (T : ℝ) (p : ℕ × ℕ) : ℝ :=
  if p ∈ below (squareCap T) ×ˢ below (squareCap T) then vol T p.1 else 0

variable {j : ℕ} {w V a : ℝ} {vol : ℝ → ℕ → ℝ} {ρ : ℕ → ℕ → ℝ}

/-- Attach a small positive moment to the product of the two summation indices.
For a large product this pays for discarding either cutoff, or both. -/
theorem VolumeEstimate.clipped_bound (h : VolumeEstimate j w V vol) (ha : 0 < a) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ᶠ T in atTop, ∀ p : ℕ × ℕ, 0 < p.1*p.2 →
      |clipped vol T p - V * T^j * (p.1:ℝ)^w| ≤
        (C * T^((j:ℝ)-κ) * (p.1:ℝ)^w) * ((p.1*p.2:ℕ):ℝ)^a := by
  obtain ⟨β, B, hb, hB, h⟩ := h
  let κ := min β ((1/400:ℝ)*a)
  have hk : 0 < κ := lt_min hb (by positivity)
  refine ⟨κ, B + |V|, hk, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with T h hT
  intro p hp
  have ht := zero_lt_one.trans_le hT
  have h₁ := Nat.pos_of_dvd_of_pos (dvd_mul_right p.1 p.2) hp
  have h₂ := Nat.pos_of_dvd_of_pos (dvd_mul_left p.2 p.1) hp
  obtain ⟨hf, hs⟩ := h p.1 h₁
  by_cases hm : ((p.1*p.2:ℕ):ℝ) ≤ innerCap T
  · have h₃ := (Nat.cast_le.mpr (Nat.le_of_dvd hp (dvd_mul_right p.1 p.2))).trans hm
    have h₄ := (Nat.cast_le.mpr (Nat.le_of_dvd hp (dvd_mul_left p.2 p.1))).trans hm
    rw [clipped, ite_eq_left (mem_product.mpr
      ⟨mem_below.mpr ⟨h₁, h₃.trans (inner_le_square hT)⟩,
       mem_below.mpr ⟨h₂, h₄.trans (inner_le_square hT)⟩⟩)]
    refine (hs h₃).trans (le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (by exact_mod_cast hp) ha.le)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_right (abs_nonneg V))
      (Real.rpow_le_rpow_of_exponent_le hT (sub_le_sub_left (min_le_left _ _) _))
      (by positivity) (by positivity)) (by positivity)
  · have hg : T^κ ≤ ((p.1*p.2:ℕ):ℝ)^a := by
      refine (Real.rpow_le_rpow_of_exponent_le hT (min_le_right β ((1/400:ℝ)*a))).trans ?_
      rw [Real.rpow_mul ht.le]
      exact Real.rpow_le_rpow (by positivity) (le_of_not_ge hm) ha.le
    have hc : |clipped vol T p| ≤ B * T^j * (p.1:ℝ)^w := by
      unfold clipped
      split
      · exact hf
      · rw [abs_zero]
        positivity
    refine (abs_sub _ _).trans ((add_le_add hc le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.le j),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← add_mul, ← add_mul]
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hg (by positivity))
    rw [mul_right_comm _ _ (T^κ), mul_assoc (B + |V|) (T^((j:ℝ)-κ)) (T^κ),
      ← Real.rpow_add ht,
      sub_add_cancel, Real.rpow_natCast]

def boxTerm (vol : ℝ → ℕ → ℝ) (ρ : ℕ → ℕ → ℝ) (T : ℝ) (p : ℕ × ℕ) : ℝ :=
  (μ p.2 : ℝ) * (clipped vol T p * ρ p.1 p.2)

theorem VolumeEstimate.term_bound (h : VolumeEstimate j w V vol)
    (hρ : Density ρ) (ha : 0 < a) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ᶠ T in atTop, ∀ p : ℕ × ℕ,
      |boxTerm vol ρ T p - V * T^j * term w ρ p| ≤
        C * T^((j:ℝ)-κ) * moment w a ρ p := by
  obtain ⟨κ, C, hk, hC, h⟩ := h.clipped_bound ha
  refine ⟨κ, C, hk, hC, ?_⟩
  filter_upwards [h] with T h
  intro p
  rcases Nat.eq_zero_or_pos (p.1*p.2) with h0 | h0
  · simp [moment, boxTerm, hρ.zero _ _ h0, hρ.zero_term h0]
  have hp := mul_le_mul_of_nonneg_left (h p h0)
    (mul_nonneg (abs_nonneg (μ p.2:ℝ)) (hρ.nonneg p.1 p.2))
  unfold boxTerm moment term
  rw [show (μ p.2 : ℝ) * (clipped vol T p * ρ p.1 p.2) -
      V * T^j * ((μ p.2:ℝ) * ((p.1:ℝ)^w * ρ p.1 p.2)) =
      (μ p.2:ℝ) * ρ p.1 p.2 * (clipped vol T p - V * T^j * (p.1:ℝ)^w) by ring,
    abs_mul, abs_mul, abs_of_nonneg (hρ.nonneg _ _), abs_mul,
    abs_of_nonneg (mul_nonneg (by positivity) (hρ.nonneg _ _))]
  exact hp.trans_eq (by ring)

theorem boxTerm_zero {T : ℝ} (p : ℕ × ℕ)
    (hp : p ∉ below (squareCap T) ×ˢ below (squareCap T)) :
    boxTerm vol ρ T p = 0 := by simp [boxTerm, clipped, hp]

theorem boxTerm_eq (T : ℝ) : ∑' p, boxTerm vol ρ T p =
    box (squareCap T) (fun m k ↦ vol T m * ρ m k) := by
  rw [tsum_eq_sum (boxTerm_zero (T := T)), sum_product]
  refine sum_congr rfl fun m hm ↦ sum_congr rfl fun k hk ↦ ?_
  simp [boxTerm, clipped, hm, hk]

/-- Power saving from the real factor, the two series tails and absolute convergence. -/
theorem VolumeEstimate.transfer (h : VolumeEstimate j w V vol)
    (hρ : Density ρ) (hw : 0 ≤ w) (hw' : w < 1) :
    PowerSaving j (fun T ↦ box (squareCap T) (fun m k ↦ vol T m * ρ m k))
      (V * series w ρ) := by
  let a := (1-w)/2
  have ha : 0 < a := by unfold a; linarith
  have hm := hρ.summable_moment hw (show w + a < 1 by unfold a; linarith)
  have hs := hρ.summable_term hw hw'
  obtain ⟨κ, C, hk, hC, h⟩ := h.term_bound hρ ha
  let D := ∑' p, moment w a ρ p
  have hD : 0 ≤ D := tsum_nonneg (fun p ↦ by unfold moment; positivity)
  refine ⟨κ, C * (1+D), hk, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with T h hT
  have hb : Summable (boxTerm vol ρ T) := summable_of_ne_finset_zero boxTerm_zero
  have hd := hb.sub (hs.mul_left (V * T^j))
  rw [← boxTerm_eq, hρ.series_eq hw hw', mul_right_comm V,
    ← hs.tsum_mul_left, ← hb.tsum_sub (hs.mul_left (V * T^j)), ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hd.norm).trans ((hd.norm.tsum_le_tsum
    (fun p ↦ by rw [Real.norm_eq_abs]; exact h p)
    (hm.mul_left (C * T^((j:ℝ)-κ)))).trans ?_)
  rw [hm.tsum_mul_left, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC.le) (by positivity)

end BeyondBox.GranvilleCount
