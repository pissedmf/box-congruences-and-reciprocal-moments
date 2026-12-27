module

public import BeyondBox.PowerProbability.Dense
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak convergence along the primes gives the required exceptional-set counts
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

open scoped Topology NNReal ENNReal

/-- The empirical measure of the prime rotation, with zero mass before
the first prime. -/
def primeOrbit (x X : ℝ) : FiniteMeasure UnitAddCircle :=
  ⟨Real.toNNReal ((primeCount X)⁻¹) •
    (∑ p ∈ primes X, Measure.dirac (p • (x : UnitAddCircle))), inferInstance⟩

/-- Vinogradov's published equidistribution theorem in weak-convergence form. -/
def PrimeEquidistribution : Prop :=
  ∀ x : ℝ, Irrational x → Tendsto (primeOrbit x) atTop
    (𝓝 (⟨volume, inferInstance⟩ : FiniteMeasure UnitAddCircle))

theorem primeOrbit_real (x X : ℝ) {E : Set UnitAddCircle} (hE : MeasurableSet E) :
    (primeOrbit x X : Measure UnitAddCircle).real E =
      ((exceptional x E X).card : ℝ) / primeCount X := by
  change (Real.toNNReal ((primeCount X)⁻¹) •
    (∑ p ∈ primes X, Measure.dirac (p • (x : UnitAddCircle))) : Measure UnitAddCircle).real E = _
  rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal ((primeCount X)⁻¹) (by unfold primeCount; positivity)]
  have he : (∑ p ∈ primes X, Measure.dirac (p • (x : UnitAddCircle))) E =
      ((exceptional x E X).card : ℝ≥0∞) := by
    rw [sum_apply]
    simp only [Measure.dirac_apply' _ hE, Set.indicator, Pi.one_apply, exceptional,
      Finset.natCast_card_filter]
  rw [Measure.real, he, ENNReal.toReal_natCast, div_eq_mul_inv, mul_comm]

theorem closed_upper (hV : PrimeEquidistribution) : Vinogradov := by
  intro x hx E hE c hc
  have hl := FiniteMeasure.limsup_measure_closed_le_of_tendsto (hV x hx) hE
  have hv : volume E < ENNReal.ofReal c :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hc
  filter_upwards [eventually_lt_of_limsup_lt (hl.trans_lt hv),
    primeCount_large.eventually (eventually_gt_atTop 0)] with X hX hπ
  have hh : (primeOrbit x X : Measure UnitAddCircle).real E < c :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hX
  rw [primeOrbit_real _ _ hE.measurableSet, div_lt_iff₀ hπ] at hh
  exact hh

def relativeCount (S : Set ℕ) (X : ℝ) := ((inSet S X).card : ℝ) / primeCount X

theorem share_of_liminf {S : Set ℕ} (hs : 0 < liminf (relativeCount S) atTop) :
    positiveShare S := by
  obtain ⟨η, hη, hη'⟩ := exists_between hs
  have hh : IsBoundedUnder (· ≥ ·) atTop (relativeCount S) := by
    refine ⟨0, show ∀ᶠ X in atTop, 0 ≤ relativeCount S X from
      Eventually.of_forall fun X => ?_⟩
    unfold relativeCount primeCount
    positivity
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf hη' hh,
    primeCount_large.eventually (eventually_gt_atTop 0)] with X hX hπ
  exact ((lt_div_iff₀ hπ).mp hX).le

/-- Both conclusions at the original lower-density hypothesis. -/
theorem positive_proportion (hV : PrimeEquidistribution) {S : Set ℕ}
    (hs : 0 < liminf (relativeCount S) atTop) :
    (∀ x : ℝ, Tendsto (fun Q => U S Q x 0) atTop (𝓝 0)) ∧
    (∀ x : ℝ, Irrational x → Tendsto (fun Q => Worst S Q x) atTop (𝓝 0)) ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ x : ℝ, Irrational x → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ Q in atTop, ∀ γ : UnitAddCircle, ∃ n : ℕ, 0 < n ∧ Supported S n ∧
        κ * Q < n ∧ (n : ℝ) ≤ Q ∧ dist (n • (x : UnitAddCircle)) γ < ε := by
  have h := closed_upper hV
  have hS := share_of_liminf hs
  exact ⟨dense_homogeneous h hS, fun _ hx => dense_irrational h hS hx, dense_witness h hS⟩

end BeyondBox.PowerProbability
