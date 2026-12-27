module

public import BeyondBox.SignedTest.Window
public import BeyondBox.SignedTest.Remainder
public import BeyondBox.SignedTest.Pruning
public import BeyondBox.SignedTest.Sieve

/-!
# The nearby-fraction sieve at quarter-power roughness
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open SparseSieve Real Filter

variable {N q : ℕ} {U L α : ℝ} {a : ℤ}

theorem Window.sieved (hl : LowerSieve)
    (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (U L : ℝ) (q : ℕ) (a : ℤ), Window N U L q α → IsCoprime a (q:ℤ) →
        c*size U L q/log N ≤ (family U L q a).card := by
  obtain ⟨κ,hκ,hlist⟩ := list_lower hl
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hlist
  refine ⟨κ/(4*1),by positivity,?_⟩
  have hβ := smallExponent_pos hα
  filter_upwards [power_large hβ (12/κ),power_large hβ 1,power_large hβ 26000,
    power_large hα Y₀,divisor_budget hβ,dyadic_depth hβ,eventually_ge_atTop (2:ℕ)]
    with N hκ' hHR hH h₀ hτ hdy hN'
  intro U L q a h ha
  let H := (N:ℝ)^(smallExponent α)
  let Y := size U L q
  let D := Y^((3:ℝ)/4)
  let z := Y^((1:ℝ)/4)
  have hN : 2 ≤ (N:ℝ) := by exact_mod_cast hN'
  have hN₁ : 1 < (N:ℝ) := by linarith
  obtain ⟨ht,hqU,hY,hYU⟩ := h.order hα hN₁
  obtain ⟨hw,hL,hz,hD⟩ := h.margins hα hN₁
  have hq := h.positive
  have hU₀ := (show (0:ℝ) < q by positivity).trans_le hqU
  have hL₀ := (show (0:ℝ) < 1 by norm_num).trans (ht.trans_le h.wide)
  have hY₁ : 1 < Y := ht.trans_le hY
  have hY' : 0 < Y := by linarith
  have hH₀ : 0 < H := zero_lt_one.trans_le hHR
  have hD₀ : 0 ≤ D := Real.rpow_nonneg hY'.le _
  have hτ' := hτ.mono (h.height.trans (pow_le_pow_right₀ hN₁.le (show 2 ≤ 3 by norm_num)))
  have hpoint (p) (hp : p ∈ pairs U L q a) : 0 < den p :=
    Nat.cast_pos.mp (hU₀.trans (den_range hU₀.le hp).1)
  have hmain := hY₀ Y (h₀.trans hY) (pairs U L q a) den hpoint
  have hcost := remainder_sum hq ha hU₀ hL₀ h.narrow hH₀.le hτ' hD₀
    (h.height.trans hdy.2) (T := 1/H^6) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact one_le_pow₀ hHR))
  have hcost' : cost (pairs U L q a) den Y D 1 ≤ Y/H^3 :=
    hcost.trans (Margin.distribution hH hD₀ hD hL hw (Nat.floor_le hH₀.le))
  have hpre := pruning hq ha hU₀ hL₀ hH₀.le
    (hτ'.mono (h.narrow.le.trans hqU)) (hτ' q hq hqU)
  have hdel : pruningCost U L z H q ≤ Y/H^3 :=
    Margin.deletion hH hL hw hz
  have hlog : log Y ≤ 2*log N := by
    have hh := log_le_log hY' (hYU.trans h.height)
    rwa [log_pow,Nat.cast_ofNat] at hh
  have hnc : 0 ≤ cost (pairs U L q a) den Y D 1 := sum_nonneg fun _ _ => abs_nonneg _
  refine Margin.after_deletion hκ le_rfl hY₁ hN₁ hlog hHR hdy.1 hκ' ?_ hpre hdel hcost'
  rw [one_mul]
  exact hmain.trans (add_le_add le_rfl (le_mul_of_one_le_left hnc (by linarith)))

/-- The sieve counts distinct denominators, since the half-open family
contains at most one permitted numerator displacement per denominator. -/
theorem nearby_fractions (hl : LowerSieve)
    (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (U L : ℝ) (q : ℕ) (a : ℤ), Window N U L q α → IsCoprime a (q:ℤ) →
        c*size U L q/log N ≤ ((family U L q a).image den).card := by
  obtain ⟨c,hc,h⟩ := Window.sieved hl hα
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℕ)] with N hn hN
  intro U L q a hw ha
  have hU : 0 ≤ U := (Nat.cast_nonneg q).trans
    (hw.order hα (by exact_mod_cast hN)).2.1
  have hi : Set.InjOn den (family U L q a) := fun _ hx _ hy hxy =>
    distinct_den hU hw.narrow (mem_family.mp hx).1 (mem_family.mp hy).1 hxy
  rw [card_image_of_injOn hi]
  exact hn U L q a hw ha

end BeyondBox.SignedTest
