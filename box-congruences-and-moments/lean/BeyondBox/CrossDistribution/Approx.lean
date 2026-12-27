module

public import BeyondBox.CrossDistribution.Intervals

/-!
# The rounded summation interval and the Dirichlet denominator alternative
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossDistribution

/-- The bounds used in the estimate allow a margin below the actual lower exponent. -/
structure Sizes (t N : ℝ) : Prop where
  large : 20 ≤ t
  low : t^200 ≤ N
  high : N ≤ t^500

variable {t N ξ : ℝ}

namespace Sizes

variable (h : Sizes t N)
include h

theorem start : 1 ≤ t := by linarith [h.large]

theorem pos : 0 < t := zero_lt_one.trans_le h.start

theorem small : 2 * t^40 ≤ N := by
  calc
    _ ≤ t * t^40 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
    _ = t^41 := by ring
    _ ≤ t^200 := pow_le_pow_right₀ h.start (by decide)
    _ ≤ _ := h.low

theorem two : 2 ≤ N := by linarith [h.small,one_le_pow₀ h.start (n := 40)]

theorem lo : N / 2 ≤ ((block N).card:ℝ) := by
  have hn : 0 ≤ N := by linarith [h.two]
  linarith [h.two,(abs_le.mp (block_size hn)).1]

theorem hi : ((block N).card:ℝ) ≤ 2*N := by
  have hn : 0 ≤ N := by linarith [h.two]
  linarith [h.two,(abs_le.mp (block_size hn)).2]

theorem lower : t^40 ≤ ((block N).card:ℝ) := by linarith [h.small,h.lo]

theorem length : 0 < (block N).card := by
  exact_mod_cast (pow_pos h.pos 40).trans_le h.lower

theorem rpow_bound : ((block N).card:ℝ)^(1/1000:ℝ) ≤ t := by
  have ht := h.pos
  have hb : ((block N).card:ℝ) ≤ t^1000 := by
    calc
      _ ≤ 2*N := h.hi
      _ ≤ t*t^500 := mul_le_mul (by linarith [h.large]) h.high
        (by linarith [h.two]) ht.le
      _ = t^501 := by ring
      _ ≤ t^1000 := pow_le_pow_right₀ h.start (by decide)
  refine (Real.rpow_le_rpow (by positivity) hb (by norm_num : (0:ℝ) ≤ 1/1000)).trans_eq ?_
  rw [← Real.rpow_natCast_mul ht.le]
  norm_num

theorem cutoff : 0 < ⌊t^18⌋₊ := Nat.floor_pos.mpr (one_le_pow₀ h.start)

theorem cutoff_low : t^18 ≤ 2 * (⌊t^18⌋₊:ℝ) := by
  have hi : (1:ℝ) ≤ ⌊t^18⌋₊ := by exact_mod_cast h.cutoff
  linarith [Nat.lt_floor_add_one (t^18)]

end Sizes

def Avoid (t N ξ : ℝ) :=
  ∀ h : ℕ, 0 < h → (h:ℝ) ≤ t^58 →
    ∀ z : ℤ, t^40 / N^2 < |(h:ℝ)*ξ - z|

/-- With the finite Dirichlet denominator limit, a small denominator would
give precisely the combined frequency and numerator in the bad event. -/
theorem approximate (h : Sizes t N) (ha : Avoid t N ξ)
    {k : ℕ} (hk : k ∈ Icc 1 ⌊t^18⌋₊) :
    ∃ q : ℚ, |(k:ℝ)*ξ - q| ≤ 1/(q.den:ℝ)^2 ∧ t^40 < (q.den:ℝ) ∧
      (q.den:ℝ) ≤ N^2 / t^40 := by
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  have ht := h.pos
  have hn : 0 < N := by linarith [h.two]
  let D := ⌊N^2 / t^40⌋₊
  have hD : 0 < D := by
    apply Nat.floor_pos.mpr
    rw [one_le_div (by positivity)]
    exact (show t^40 ≤ N by linarith [h.small]).trans
      (le_self_pow₀ (by linarith [h.two]) (by decide))
  obtain ⟨q,hq,hqd⟩ := dirichlet ((k:ℝ)*ξ) D hD
  have h₀ : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  have h₁ : (q.den:ℝ) ≤ D := by exact_mod_cast hqd
  have h₂ : (D:ℝ) ≤ N^2 / t^40 := Nat.floor_le (by positivity)
  refine ⟨q,hq.trans (one_div_le_one_div_of_le (by positivity) ?_),?_,h₁.trans h₂⟩
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) h₀.le
  by_contra! hq'
  have hk' : (k:ℝ) ≤ t^18 := (show (k:ℝ) ≤ ⌊t^18⌋₊ by exact_mod_cast hk₂).trans
    (Nat.floor_le (by positivity))
  have hkq : ((q.den*k:ℕ):ℝ) ≤ t^58 := by
    rw [Nat.cast_mul,show t^58 = t^40*t^18 by ring]
    exact mul_le_mul hq' hk' (by positivity) (by positivity)
  have hh := ha (q.den*k) (Nat.mul_pos q.den_pos hk₁) hkq q.num
  have he : ((q.den*k:ℕ):ℝ)*ξ - q.num = ((k:ℝ)*ξ-q)*q.den := by
    rw [Nat.cast_mul, Rat.cast_def]
    field_simp
  rw [he, abs_mul,abs_of_pos h₀] at hh
  refine hh.not_ge ((mul_le_mul_of_nonneg_right hq h₀.le).trans ?_)
  rw [← div_div, div_mul_cancel₀ _ h₀.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have hfloor : N^2 / t^40 < (D:ℝ)+1 := Nat.lt_floor_add_one _
  linarith [(div_lt_iff₀ (by positivity : 0 < t^40)).mp hfloor]

end BeyondBox.CrossDistribution
