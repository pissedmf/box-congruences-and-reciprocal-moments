module

public import BeyondBox.TwistAsymptotic.Candidate
public import BeyondBox.TwistAsymptotic.Dyadic
public import BeyondBox.TwistAsymptotic.Gain
public import Mathlib.Data.Rat.Lemmas

/-!
# Every surviving record produces a direction between the two cutoffs
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- The opposite side of the standard canonical-height comparison. -/
def HeightUpper (A B : ℤ) (height : ℕ → ℚ → ℝ) (C : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → Squarefree d → ∀ x y : ℚ, (d : ℚ) * y ^ 2 = cubic A B x →
    height d x ≤ Real.log (naive x) / 2 + C

namespace Candidate

variable {A B : ℤ} {height : ℕ → ℚ → ℝ} {C K δ X a b α₁ α₂ : ℝ}

theorem naive_eq (p : Candidate A B) : naive p.x = max (p.a : ℝ) (p.b : ℝ) := by
  have hc : Nat.Coprime (p.a : ℤ).natAbs (p.b : ℤ).natAbs := by simpa using p.primitive
  have hp : (0 : ℤ) < p.b := by exact_mod_cast p.b_pos
  have hn : p.x.num = p.a := by simpa [x] using Rat.num_div_eq_of_coprime hp hc
  have hd : p.x.den = p.b := by
    have he : (p.x.den : ℤ) = p.b := by simpa [x] using Rat.den_div_eq_of_coprime hp hc
    exact_mod_cast he
  simp [naive, hn, hd]

/-- The dyadic ranges used for the numerator a and the squarefree
factor j of the denominator. The constants have no dependence on X. -/
structure Fits (p : Candidate A B) (δ K X : ℝ) (i : DyadicIndex) : Prop where
  d_lower : δ * X ≤ p.d
  d_upper : (p.d : ℝ) ≤ X
  a_lower : K * 2 ^ i.1 ≤ p.a
  a_upper : (p.a : ℝ) < 2 * (K * 2 ^ i.1)
  b_upper : (p.b : ℝ) ≤ 2 * (K * 2 ^ i.1)
  j_lower : (1 : ℝ) * 2 ^ i.2 ≤ p.j
  j_upper : (p.j : ℝ) < 2 * (1 * 2 ^ i.2)

theorem Fits.unique {p : Candidate A B} {i j : DyadicIndex}
    (hi : p.Fits δ K X i) (hj : p.Fits δ K X j) (hk : 1 ≤ K) : i = j := by
  have he := dyadic_unique hi.a_lower hi.a_upper hj.a_lower hj.a_upper (by linarith)
  have hf := dyadic_unique hi.j_lower hi.j_upper hj.j_lower hj.j_upper zero_le_one
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  change a = c at he
  change b = d at hf
  rw [he, hf]

theorem Fits.height_bounds {p : Candidate A B} {i : DyadicIndex} (hf : p.Fits δ K X i)
    (hk : 1 ≤ K) (g : HeightData A B height C) (gu : HeightUpper A B height C) :
    (i.1 : ℝ) * Real.log 2 / 2 - C ≤ height p.d p.x ∧
    height p.d p.x ≤ (i.1 : ℝ) * Real.log 2 / 2 + Real.log (2 * K) / 2 + C := by
  have hlow : (2 : ℝ) ^ i.1 ≤ naive p.x := by
    rw [naive_eq]
    exact le_trans (le_mul_of_one_le_left (by positivity) hk)
      (hf.a_lower.trans (le_max_left _ _))
  have hhi : naive p.x ≤ 2 * K * 2 ^ i.1 := by
    rw [naive_eq, mul_assoc]
    exact max_le hf.a_upper.le hf.b_upper
  have h₂ : 0 < (2 : ℝ) ^ i.1 := by positivity
  have hk' := one_pos.trans_le hk
  have hl := Real.log_le_log h₂ hlow
  have hu := Real.log_le_log (h₂.trans_le hlow) hhi
  rw [Real.log_pow] at hl
  rw [Real.log_mul (by positivity) h₂.ne', Real.log_pow] at hu
  obtain ⟨y, hy⟩ := p.on_twist
  have hd := Nat.pos_of_ne_zero p.squarefree.ne_zero
  constructor
  · linarith [g.lower p.d hd p.squarefree p.x y hy]
  · linarith [gu p.d hd p.squarefree p.x y hy]

theorem between (hk : 1 ≤ K) (hd : 0 < δ) (ha : 0 < α₁) (hb : α₁ < α₂)
    (hl : 1 / 4 + 2 * α₁ < a) (hu : b < 1 / 4 + 2 * α₂) (hb' : 0 < b)
    (g : HeightData A B height C) (gu : HeightUpper A B height C) :
    ∀ᶠ X in atTop, ∀ i ∈ transitionPairs a b X, ∀ p : Candidate A B, p.Fits δ K X i →
      (⟨p.d, p.x⟩ : Σ _d : ℕ, ℚ) ∈ newDirections (positiveTwists X)
        (pointRows A B height C α₁ X) (pointRows A B height C α₂ X) := by
  have ht₁ := Real.tendsto_log_atTop.const_mul_atTop
    (show 0 < a / 2 - (1 / 8 + α₁) by linarith)
  have ht₂ := Real.tendsto_log_atTop.const_mul_atTop
    (show 0 < (1 / 8 + α₂) - b / 2 by linarith)
  filter_upwards [eventually_gt_atTop (1 : ℝ), ht₁.eventually_ge_atTop C,
    ht₂.eventually_ge_atTop (Real.log (2 * K) / 2 + C - (1 / 8 + α₂) * Real.log δ)]
    with X hx ht ht'
  intro i hi p hf
  obtain ⟨hi₁, hi₂⟩ := window_logs hb' hx hi
  obtain ⟨hlow, hhigh⟩ := hf.height_bounds hk g gu
  have hp : 0 < p.d := Nat.pos_of_ne_zero p.squarefree.ne_zero
  have hp1 : 1 ≤ (p.d : ℝ) := by exact_mod_cast (show 1 ≤ p.d from hp)
  have hd' : p.d ∈ positiveTwists X := positiveTwists_mem.mpr ⟨hp, hf.d_upper, p.squarefree⟩
  have hx' : 0 < X := one_pos.trans hx
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.log_le_log (one_pos.trans_le hp1) hf.d_upper) (show 0 ≤ 1 / 8 + α₁ by linarith)
  have he := Real.log_le_log (mul_pos hd hx') hf.d_lower
  rw [Real.log_mul hd.ne' hx'.ne'] at he
  have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 / 8 + α₂ by linarith)
  have hm : (1 / 8 + α₁) * Real.log p.d < height p.d p.x := by linarith
  have hs : height p.d p.x ≤ (1 / 8 + α₂) * Real.log p.d := by linarith
  have hpos := lt_of_le_of_lt (mul_nonneg (show 0 ≤ 1 / 8 + α₁ by linarith)
    (Real.log_nonneg hp1)) hm
  refine mem_sigma.mpr ⟨hd', mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · exact (pointRows_mem g hd').mpr ⟨p.on_twist, hpos, hs⟩
  · exact fun h => hm.not_ge ((pointRows_mem g hd').mp h).2.2

end Candidate
end BeyondBox.TwistAsymptotic
