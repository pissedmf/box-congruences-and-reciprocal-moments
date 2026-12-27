module

public import BeyondBox.DyadicMax.Profile
public import BeyondBox.DyadicMax.Bands
public import BeyondBox.SelbergArc.Base

/-!
# The per-level arc variance input on nested finite lists
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Filter Pairs.Variance SelbergArc

variable {ι : Type*} [DecidableEq ι] {s : ℕ → Finset ι} {ξ : ι → ℝ} {μ κ : ℝ}

/-- A fixed list block level and fixed half-open interval at a time.
Here `2^a` is the full upper list size. -/
def ListVariance (s : ℕ → Finset ι) (ξ : ι → ℝ) (μ : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/μ → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℕ in atTop, ∀ i ≤ a, ∀ u p : ℝ,
      1 / ((2:ℝ)^a)^2 ≤ p → p ≤ 1/2 →
        ∑ k ∈ range (2^(a-i)), avg (fun y =>
          (count (s ((k+1)*2^i) \ s (k*2^i)) ξ y u p -
            ((s ((k+1)*2^i) \ s (k*2^i)).card:ℝ) * p)^2) ≤
          C * ((2:ℝ)^a)^ε * profile (4*θ) (2*θ) ((2:ℝ)^a) p

theorem count_difference {f g : Finset ι} (h : f ⊆ g) (ξ : ι → ℝ) (u p y : ℝ) :
    (count g ξ y u p - (g.card:ℝ)*p) - (count f ξ y u p - (f.card:ℝ)*p) =
      count (g \ f) ξ y u p - ((g \ f).card:ℝ)*p := by
  have hc : count (g \ f) ξ y u p + count f ξ y u p = count g ξ y u p := by
    unfold count
    exact sum_sdiff h
  rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h), ← hc]
  ring

theorem profile_double {r X p : ℝ} (hr : 0 ≤ r) (hX : 0 < X) (hp : 0 ≤ p) (q : ℝ) :
    profile r q (2*X) p ≤ 16 * profile r q X p := by
  have ha : (2:ℝ)^(4-r) ≤ 16 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (sub_le_self (4:ℝ) hr)).trans
    norm_num
  unfold profile
  rw [Real.mul_rpow (by norm_num) hX.le]
  calc
    _ = 4 * (X^2 * p) + 2^(4-r) * (X^(4-r) * p^q) := by ring
    _ ≤ 16 * (X^2 * p) + 16 * (X^(4-r) * p^q) :=
      add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (mul_le_mul_of_nonneg_right ha (by positivity))
    _ = _ := by ring

/-- Re-index the list bound at `2X`, retaining lengths `p ≥ X⁻²`. -/
theorem ListVariance.doubled (h : ListVariance s ξ μ) (hμ : 2 ≤ μ) (hκ : μ < κ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ m : ℕ in atTop, ∀ i ≤ m+1, ∀ u p : ℝ,
      1 / (scale m)^2 ≤ p → p ≤ 1/2 →
        ∑ k ∈ range (2^(m+1-i)), avg (fun y =>
          (count (s ((k+1)*2^i) \ s (k*2^i)) ξ y u p -
            ((s ((k+1)*2^i) \ s (k*2^i)).card:ℝ) * p)^2) ≤
          A * (scale m)^ε * profile (4/κ) (2/κ) (scale m) p := by
  have hm : 0 < μ := by linarith
  have hk := hm.trans hκ
  obtain ⟨C,hC,hC'⟩ := h (1/κ) (by positivity) (one_div_lt_one_div_of_lt hm hκ) ε hε
  refine ⟨C * 2^ε * 16, by positivity, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hC'] with m hb i hi u p hp hp'
  have hx := scale_pos m
  have he : (2:ℝ)^(m+1) = 2 * scale m := by rw [scale,pow_succ,mul_comm]
  have hlow : 1 / ((2:ℝ)^(m+1))^2 ≤ p := by
    rw [he]
    exact (one_div_le_one_div_of_le (by positivity)
      ((sq_le_sq₀ hx.le (by positivity)).mpr (by linarith))).trans hp
  have hv := hb i hi u p hlow hp'
  rw [he, Real.mul_rpow (by norm_num) hx.le, mul_one_div, mul_one_div] at hv
  apply hv.trans
  have hp₀ : 0 ≤ p := (by positivity : 0 ≤ 1 / (scale m)^2).trans hp
  apply (mul_le_mul_of_nonneg_left
    (profile_double (by positivity : 0 ≤ 4/κ) hx hp₀ (2/κ))
    (show 0 ≤ C * (2^ε * (scale m)^ε) by positivity)).trans_eq
  ring

end BeyondBox.DyadicMax
