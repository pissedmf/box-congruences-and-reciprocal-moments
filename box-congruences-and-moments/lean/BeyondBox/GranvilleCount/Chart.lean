module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.FieldTheory.Separable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Simple real roots and uniform angular sublevel bounds
-/

@[expose] public section

noncomputable section

open Filter Polynomial
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped Topology

/-- The two ratio charts of a separable binary form satisfy this condition. -/
def RegularChart (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ ∀ t : ℝ, g t = 0 → ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt g d t

theorem polynomial_regular {p : ℝ[X]} (hp : p.Separable) :
    RegularChart (fun t ↦ p.eval t) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun t ↦ (p.hasDerivAt t).continuousAt), fun t ht ↦ ⟨p.derivative.eval t, ?_, p.hasDerivAt t⟩⟩
  obtain ⟨a,b,h⟩ := hp
  intro he
  have h' := congrArg (Polynomial.eval t) h
  simp [ht, he] at h'

variable {g : ℝ → ℝ}

theorem RegularChart.at_point (hg : RegularChart g) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 t, |x - t| ≤ C * |g x| := by
  by_cases h : g t = 0
  · obtain ⟨d, hd, hd'⟩ := hg.2 t h
    have he : 0 < |d|/2 := half_pos (abs_pos.mpr hd)
    refine ⟨(|d|/2)⁻¹, inv_pos.mpr he, ?_⟩
    have ht := hd'.tendsto_slope.abs.eventually
      (lt_mem_nhds (half_lt_self (abs_pos.mpr hd)))
    rw [eventually_nhdsWithin_iff] at ht
    filter_upwards [ht] with x hx
    by_cases hxt : x = t
    · simp [hxt, h]
    specialize hx hxt
    have hpos := abs_pos.mpr (sub_ne_zero.mpr hxt)
    rw [slope_def_field, h, sub_zero, abs_div] at hx
    exact (le_inv_mul_iff₀ he).mpr ((lt_div_iff₀ hpos).mp hx).le
  · have he : 0 < |g t|/2 := half_pos (abs_pos.mpr h)
    refine ⟨(|g t|/2)⁻¹, inv_pos.mpr he, ?_⟩
    have ht := (hg.1.continuousAt (x := t)).abs.eventually
      (lt_mem_nhds (half_lt_self (abs_pos.mpr h)))
    filter_upwards [ht, Metric.ball_mem_nhds t zero_lt_one] with x hx hx'
    have hb : |x - t| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hx'
    exact hb.le.trans ((le_inv_mul_iff₀ he).mpr (by simpa using hx.le))

theorem RegularChart.cover (hg : RegularChart g) :
    ∃ s : Finset ℝ, ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
      ∃ r ∈ s, |t - r| ≤ C * |g t| := by
  choose c hc h using hg.at_point
  obtain ⟨s, _, hs⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).elim_nhds_subcover
    (fun r ↦ {t | |t-r| ≤ c r * |g t|}) (fun x _ ↦ h x)
  have hn : 0 ≤ ∑ r ∈ s, c r := Finset.sum_nonneg (fun r _ ↦ (hc r).le)
  refine ⟨s, 1 + ∑ r ∈ s, c r, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hs (abs_le.mp ht))
  obtain ⟨hr, he⟩ := Set.mem_iUnion.mp hr
  have hrc := Finset.single_le_sum (f := c) (fun i _ ↦ (hc i).le) hr
  exact ⟨r, hr, le_trans he (mul_le_mul_of_nonneg_right
    (hrc.trans (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _))⟩

/-- On a chart the sublevel set in an annulus is covered by a fixed finite
family of strips, each of width at most `2C/R^(n-1)`. -/
theorem RegularChart.strips (hg : RegularChart g) (n : ℕ) :
    ∃ s : Finset ℝ, ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R →
      ∀ x y : ℝ, R ≤ |x| → |y| ≤ |x| → |x^(n+1) * g (y/x)| ≤ 1 →
      ∃ r ∈ s, |y - r*x| ≤ C/R^n := by
  obtain ⟨s,C,hC,h⟩ := hg.cover
  refine ⟨s,C,hC,fun R hR x y hx hy hxy ↦ ?_⟩
  have hx' := hR.trans_le hx
  have hx0 := abs_pos.mp hx'
  obtain ⟨r,hr,he⟩ := h (y/x) (by rw [abs_div]; exact (div_le_one hx').mpr hy)
  rw [abs_mul, abs_pow, pow_succ] at hxy
  refine ⟨r,hr,?_⟩
  rw [show y-r*x = (y/x-r)*x by rw [sub_mul, div_mul_cancel₀ _ hx0],
    abs_mul, le_div_iff₀ (pow_pos hR _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he hx'.le)
    (pow_le_pow_left₀ hR.le hx n) (by positivity) (by positivity)).trans ?_
  calc
    _ = C * (|x|^n * |x| * |g (y/x)|) := by ring
    _ ≤ C := mul_le_of_le_one_right hC.le hxy

end BeyondBox.GranvilleCount
