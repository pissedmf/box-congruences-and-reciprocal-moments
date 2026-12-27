module

public import BeyondBox.DyadicMax.Intervals

/-!
# Exact-mean absolute errors at the shortest admissible scale
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Filter MeasureTheory MovingDimension

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ} {μ c : ℝ}

theorem intervalCost_nonneg {K : ℝ} (hK : 0 < K) (a b : ℝ) :
    0 ≤ intervalCost K a b := by
  unfold intervalCost endpointCost
  positivity

theorem absolute_error {F M X K t β a b : ℝ}
    (hX : 0 < X) (hM : 0 < M) (hK : 0 < K)
    (hsize : M ≤ 2*c*X^2)
    (h : |F / (M*X^(-t)) - (b-a)| ≤ intervalCost K a b * X^(-β)) :
    |F - M*X^(-t)*(b-a)| ≤ 2*c * intervalCost K a b * X^(2-t-β) := by
  have hmp : 0 < M * X^(-t) := by positivity
  have hcost := intervalCost_nonneg hK a b
  calc
    _ = |(F / (M*X^(-t)) - (b-a)) * (M*X^(-t))| := by
      rw [sub_mul, div_mul_cancel₀ _ hmp.ne', mul_comm (b-a)]
    _ = |F / (M*X^(-t)) - (b-a)| * (M*X^(-t)) := by rw [abs_mul, abs_of_pos hmp]
    _ ≤ (intervalCost K a b * X^(-β)) * (2*c*X^2 * X^(-t)) :=
      mul_le_mul h (mul_le_mul_of_nonneg_right hsize (by positivity)) hmp.le (by positivity)
    _ = _ := by
      rw [show 2-t-β = 2 + -t + -β by ring, Real.rpow_add hX, Real.rpow_add hX, Real.rpow_two]
      ring

variable [DecidableEq ι]

/-- At the left endpoint of the scale window the absolute error carries exponent
`2-t-β`, centered at the exact finite mean. -/
theorem ListVariance.ae_absolute (h : ListVariance s ξ μ) (hs : Monotone s)
    (h₀ : s 0 = ∅) (hμ : 2 ≤ μ) (hc : 0 < c) (hg : Growth s c) :
    ∀ᵐ y ∂Pairs.Variance.law, ∀ t β : ℝ, 0 < t → 0 < β → β < gain μ t / (3-2/μ) →
      ∀ a b : ℝ, a < b → ∀ᶠ n : ℕ in atTop,
        ∀ J : Set ℝ, Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b →
          |intervalCount (s n) ξ y ((n:ℝ)^(-t)) J - (s n).card*(n:ℝ)^(-t)*(b-a)| ≤
            2*c * intervalCost (2/c) a b * (n:ℝ)^(2-t-β) := by
  filter_upwards [h.ae_intervals hs h₀ hμ hc hg] with y hy
  intro t β ht hβ ha a b hab
  have hp : 0 < cutoff a b := by unfold cutoff; positivity
  filter_upwards [hy t β ht hβ ha a b hab, eventual_mesh ht hp, mass_from_growth hc hg,
    hg.eventually_bounds hc zero_lt_one, eventually_gt_atTop 0]
      with n hn hcut hlo hhi hpos J hJ hJ'
  have hm : 0 < ((s n).card:ℝ) :=
    pos_of_mul_pos_right ((by positivity : 0 < (n:ℝ)^2).trans_le hlo) (by positivity)
  have hm' : ((s n).card:ℝ) ≤ 2*c*(n:ℝ)^2 := by linarith only [hhi.2]
  exact absolute_error (by positivity) hm (by positivity) hm'
    (hn _ le_rfl hcut J hJ hJ')

/-- B08 at irrationality exponent two and scale exponent eleven tenths. -/
theorem ListVariance.eleven_tenths (h : ListVariance s ξ 2) (hs : Monotone s)
    (h₀ : s 0 = ∅) (hc : 0 < c) (hg : Growth s c) :
    ∀ᵐ y ∂Pairs.Variance.law, ∀ ε : ℝ, 0 < ε → ∀ a b : ℝ, a < b →
      ∀ᶠ n : ℕ in atTop, ∀ J : Set ℝ, Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b →
        |intervalCount (s n) ξ y ((n:ℝ)^(-(11/10:ℝ))) J -
          (s n).card * (n:ℝ)^(-(11/10:ℝ)) * (b-a)| ≤
            2*c * intervalCost (2/c) a b * (n:ℝ)^(9/20+ε) := by
  filter_upwards [h.ae_absolute hs h₀ le_rfl hc hg] with y hy
  intro ε hε a b hab
  let β := 9/20 - min ε (9/40)
  have hβ : 0 < β := by
    unfold β
    linarith [min_le_right ε (9/40)]
  have hβ' : β < gain 2 (11/10) / (3-2/2) := by
    rw [show gain 2 (11/10) / (3-2/2) = 9/20 by norm_num [gain]]
    exact sub_lt_self _ (lt_min hε (by norm_num))
  have hβ'' : 2 - 11/10 - β ≤ 9/20+ε := by
    unfold β
    linarith [min_le_left ε (9/40)]
  filter_upwards [hy (11/10) β (by norm_num) hβ hβ' a b hab, eventually_ge_atTop 1]
    with n hn hn' J hJ hJ'
  have hcost := intervalCost_nonneg (by positivity : 0 < 2/c) a b
  exact (hn J hJ hJ').trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn') hβ'') (by positivity))

end BeyondBox.DyadicMax
