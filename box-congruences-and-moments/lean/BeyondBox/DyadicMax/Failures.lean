module

public import BeyondBox.DyadicMax.Tables
public import BeyondBox.DyadicMax.Decay

/-!
# Joint dyadic failure sets for one-sided counters
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Pairs.Variance Filter MeasureTheory

variable {ι : Type*} {c t β r q ε A : ℝ} {m : ℕ}

/-- Eventually even the finest cell in every selected band has size at least `X⁻²`. -/
theorem eventually_finest (hc : 0 < c) (hβ : 0 ≤ β) (htβ : t+β < 2) :
    ∀ᶠ m in atTop, 1 / (scale m)^2 ≤ c * (scale m)^(-t) / 2^(depth β m) := by
  have hw : 0 < 2-t-β := by linarith
  have hlim := tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hw)
  filter_upwards [hlim.eventually (eventually_ge_atTop (2/c))] with m hm
  have hx := scale_pos m
  have hk : 2/c ≤ (scale m)^(2-t-β) := by
    rw [scale_pow, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    exact hm
  rw [Real.rpow_sub hx, Real.rpow_sub hx, Real.rpow_two] at hk
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity) (cells_upper hβ m))
  rw [Real.rpow_neg hx.le]
  field_simp at hk ⊢
  linarith

/-- Number of tests times the two Cauchy--Schwarz losses. -/
theorem tests_price (s : Finset ι) (c t : ℝ) (hm : 1 ≤ m) (hβ : β ≤ 1) :
    ((s ×ˢ bands c t m).card:ℝ) *
      (((((m+1:ℕ):ℝ)+1)^2) * ((depth β m:ℝ)+1)^2) ≤
      108 * (s.card:ℝ) * (m:ℝ)^5 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc : ((bands c t m).card:ℝ) ≤ 3*m := by
    exact_mod_cast (show (bands c t m).card ≤ 3*m by
      have := card_bands_le c t m
      omega)
  have ha : (((m+1:ℕ):ℝ)+1) ≤ 3*m := by push_cast; linarith
  have hb : (depth β m:ℝ)+1 ≤ 2*m := by
    have : (depth β m:ℝ) ≤ m := by exact_mod_cast depth_le hβ m
    linarith
  rw [card_product, Nat.cast_mul]
  calc
    _ ≤ ((s.card:ℝ) * (3*m)) * ((3*(m:ℝ))^2 * (2*(m:ℝ))^2) := by gcongr
    _ = _ := by ring

namespace Counter

variable (C : Counter ι)

/-- Failure at some list size, some length in a selected grid and some direction. -/
def failures (s : Finset ι) (c t β : ℝ) (m : ℕ) : Set ℝ :=
  {y | ∃ z ∈ (s ×ˢ bands c t m), ∃ n ≤ 2^(m+1), ∃ w ≤ 2^(depth β m),
    (scale m)^(-β) * ((scale m)^2 * band z.2) <
      |C.table z.1 (band z.2) (depth β m) n w y|}

theorem failures_bound {s : Finset ι} (hm : 1 ≤ m) (hc : 0 < c)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hq : q ≤ 1) (hA : 0 ≤ A)
    (hmin : 1 / (scale m)^2 ≤ c * (scale m)^(-t) / 2^(depth β m))
    (hB : ∀ z ∈ s, C.BlockBound z m r q (A * (scale m)^ε)) :
    law.real (C.failures s c t β m) ≤
      (108 * (s.card:ℝ) * A) * (m:ℝ)^5 * (scale m)^ε * tail r q t β c 2 (scale m) := by
  have hx := scale_pos m
  have hp (z) (hz : z ∈ (s ×ˢ bands c t m)) : c * (scale m)^(-t) ≤ band z.2 :=
    (mem_filter.mp (mem_product.mp hz).2).2
  have hfin (z) (hz : z ∈ (s ×ˢ bands c t m)) :
      1 / (scale m)^2 ≤ band z.2 / 2^(depth β m) :=
    hmin.trans (div_le_div_of_nonneg_right (hp z hz) (by positivity))
  have h := joint_power_tail (s ×ˢ bands c t m)
    (fun z => C.table z.1 (band z.2) (depth β m)) (fun z => band z.2) (m+1)
    (depth β m) hx hc (by norm_num : (0:ℝ) < 2) hq
    (show 0 ≤ A * (scale m)^ε by positivity) hp (cells_upper hβ m)
    (fun z _ => C.table_good z.1 _ _) (fun z _ => C.table_empty z.1 _ _)
    (fun z _ => C.table_at_zero z.1 _ _)
    (fun z hz => C.table_blocks (hB z.1 (mem_product.mp hz).1) (band_pos z.2)
      (band_le_half z.2) (hfin z hz))
  apply h.trans
  refine mul_le_mul_of_nonneg_right ?_ (by unfold tail; positivity)
  have hcost := mul_le_mul_of_nonneg_right (tests_price s c t hm hβ')
    (show 0 ≤ A * (scale m)^ε by positivity)
  convert hcost using 1 <;> ring

/-- Almost surely all selected grid tests succeed at all sufficiently large list scales. -/
theorem ae_grid_success {s : Finset ι} (hc : 0 < c)
    (ht : 0 ≤ t) (hβ : 0 ≤ β) (hq : q ≤ 1) (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (h₁ : ε + (2*β-2+t) < 0) (h₂ : ε + (β*(3-q)-r+t*(2-q)) < 0)
    (hB : ∀ᶠ m in atTop, ∀ z ∈ s, C.BlockBound z m r q (A * (scale m)^ε)) :
    ∀ᵐ y ∂law, ∀ᶠ m in atTop, y ∉ C.failures s c t β m := by
  refine ae_of_tail (d := 5) (K := 108 * (s.card:ℝ) * A) (c := c) (E := 2) h₁ h₂ ?_
  filter_upwards [hB, eventually_ge_atTop 1, eventually_finest hc hβ (by linarith : t+β < 2)]
    with m hm hm' hmin
  exact C.failures_bound hm' hc hβ (by linarith) hq hA hmin hm

end Counter

end BeyondBox.DyadicMax
