module

public import BeyondBox.TupleBudgets.Reserve
public import BeyondBox.TupleBudgets.Mertens

/-!
# Sieve order and interval length on the two logarithmic scales
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

/-- Numerical inequalities needed only once, independent of the selected patterns. -/
structure LargeScale (P : ProductInput) (L A η : ℝ) : Prop where
  large : 2 ≤ L
  logLarge : 1 ≤ log L
  growth : Growth L 0 6 η
  threshold : P.threshold ≤ L^η
  low : L^η ≤ L^((1:ℝ)/2)
  mid : L^((1:ℝ)/2) ≤ primeLimit L
  high : primeLimit L ≤ L
  left : 2 / P.C ≤ L
  largest : 7 * log L + 4 * sieveOrder L 6 * primeLimit L ≤ L / A

theorem scale_eventually (P : ProductInput) {A η : ℝ}
    (hA : 0 < A) (hη : 0 < η) (hη' : η ≤ 1/2) :
    ∀ᶠ L : ℝ in atTop, LargeScale P L A η := by
  let B := 14 / log 2 + 1
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hB : 0 < B := by unfold B; positivity
  filter_upwards [eventually_ge_atTop (2:ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    growth_eventually 0 (by norm_num : (0:ℝ)≤6) hη,
    (tendsto_rpow_atTop hη).eventually_ge_atTop P.threshold,
    absorb_constant 1 2 (by norm_num : (0:ℝ)<1/2),
    eventually_ge_atTop (2/P.C), tendsto_log_atTop.eventually_ge_atTop (8*B*A),
    log_small (show (0:ℝ)<1 by norm_num) 7
      (show 0 < 1/(2*A) by positivity)] with L hL hl hg ht hpow hc hb hlog
  have hp : 0 < L := by linarith
  have h₁ : 1 ≤ L := by linarith
  have hz : 0 < log L := by linarith
  have hu : 1 ≤ (log L)^2 := one_le_pow₀ hl
  refine ⟨hL,hl,hg,ht,Real.rpow_le_rpow_of_exponent_le h₁ hη',?_,?_,hc,?_⟩
  · rw [primeLimit, le_div_iff₀ (by positivity)]
    rw [one_mul] at hpow
    refine (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hp.le _)).trans_eq ?_
    rw [← Real.rpow_add hp,add_halves,Real.rpow_one]
  · exact div_le_self hp.le hu
  · have hj : (sieveOrder L 6:ℝ) ≤ B * log L := by
      have hj₀ := Nat.ceil_lt_add_one (by positivity : 0 ≤ ((6:ℝ)+8) * log L / log 2)
      unfold sieveOrder B
      rw [mul_div_right_comm] at hj₀ ⊢
      linarith
    have hcost : 4 * (B * log L) * primeLimit L ≤ L / (2*A) := by
      unfold primeLimit
      field_simp
      linarith
    have h₀ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ)≤4))
      (by unfold primeLimit; positivity : 0 ≤ primeLimit L)
    rw [Real.rpow_one] at hlog
    have hsum : 1 / (2*A) * L + L / (2*A) = L / A := by field_simp; ring
    exact (add_le_add hlog (h₀.trans hcost)).trans_eq hsum

variable {P : ProductInput} {L A η : ℝ}

namespace LargeScale

variable (g : LargeScale P L A η)
include g

theorem positive : 0 < L := by linarith [g.large]

theorem ordinary {u H : ℝ} (hu : 1 ≤ u) (hh : u * L^η / 2 ≤ log H) :
    7 * log L + 4 * sieveOrder L 6 * u ≤ log H := by
  have hp := Real.rpow_nonneg g.positive.le η
  have hx := le_mul_of_one_le_left hp hu
  have hj := mul_le_mul_of_nonneg_right g.growth.order (zero_le_one.trans hu)
  linarith [g.growth.length]

theorem reciprocal : reciprocalMass (logPrimes L) ≤ 2 * log L := by
  obtain ⟨_,hr,hm,_⟩ := P.since (g.threshold.trans (g.low.trans (g.mid.trans g.high)))
  exact reciprocal_log g.positive P.positive hr (hm _ le_rfl) le_rfl g.left

theorem all_tests {D : Plan} {u : ℝ} (K : ℕ) (hu : 1 ≤ u) (huL : u ≤ L)
    (h : Limits D L (L^η) u) : D.Accuracy K L⁻¹ := by
  obtain ⟨h₀,hr,hm,he⟩ := P.since g.threshold
  exact accuracy K g.large (zero_lt_one.trans_le h₀) P.positive P.nonneg hr hm he
    hu huL h g.reciprocal

end LargeScale

end BeyondBox.TupleBudgets
