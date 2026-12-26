module

public import BeyondBox.Pairs.Summation

/-!
# An antiderivative up to a term integrable on the half-line
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open MeasureTheory

namespace PrimeSum

variable {U V z D : ℝ} {s : Finset ℕ}

def rem (z t : ℝ) := sin (z*t) / (z*t)

def main (V z t : ℝ) := (log V - log t)*cos (z*t) + rem z t

def deriv (V z t : ℝ) := (log V - log t)*slope z t - sin (z*t)/(z*t^2)

theorem calc_main {t : ℝ} (ht : 0 < t) (hz : z ≠ 0) (V : ℝ) :
    HasDerivAt (main V z) (deriv V z t) t := by
  have he : HasDerivAt (fun y => z*y) z t := by simpa using (hasDerivAt_id' t).const_mul z
  have h := (((hasDerivAt_log ht.ne').const_sub (log V)).mul (cosine z t)).add
    (he.sin.div he (mul_ne_zero hz ht.ne'))
  convert h using 1
  · rfl
  unfold deriv slope
  field_simp
  ring

theorem calc_majorant {t : ℝ} (ht : 0 < t) (A : ℝ) :
    HasDerivAt (fun y => -A/y) (A/t^2) t := by
  have h := (hasDerivAt_const t (-A)).div (hasDerivAt_id' t) ht.ne'
  convert h using 1
  simp

theorem base {g : ℝ → ℝ} (hu : 0 < U) (hv : U ≤ V) (hz : z ≠ 0)
    (hg : IntervalIntegrable g volume U V) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ t ∈ Set.Icc U V, |g t - deriv V z t| ≤ A/t^2) :
    |(∫ t in U..V, g t) - (main V z V - main V z U)| ≤ A/U := by
  have hp (x : ℝ) (hx : x ∈ Set.uIcc U V) : 0 < x := by
    rw [Set.uIcc_of_le hv] at hx
    exact hu.trans_le hx.1
  have hd : ContinuousOn (deriv V z) (Set.uIcc U V) := by
    unfold deriv slope
    fun_prop (disch := first | exact hz | intro x hx; have := hp x hx; exact this.ne' | intro x hx; exact mul_ne_zero hz (pow_ne_zero _ (hp _ hx).ne'))
  have hb : ContinuousOn (fun t => A/t^2) (Set.uIcc U V) := by
    fun_prop (disch := intro x hx; exact pow_ne_zero _ (hp _ hx).ne')
  have hj := hd.intervalIntegrable (μ := volume)
  have hk := hb.intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => calc_main (hp t ht) hz V) hj,
    ← intervalIntegral.integral_sub hg hj]
  refine (intervalIntegral.abs_integral_le_integral_abs hv).trans
    ((intervalIntegral.integral_mono_on hv (hg.sub hj).abs hk h).trans ?_)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => calc_majorant (hp t ht) A) hk,neg_div,neg_div]
  linarith [div_nonneg ha (hu.le.trans hv)]

end PrimeSum

end BeyondBox.Pairs
