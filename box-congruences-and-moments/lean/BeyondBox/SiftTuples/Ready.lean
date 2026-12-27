module

public import BeyondBox.SiftTuples.Bands
public import BeyondBox.SiftTuples.Plan
public import BeyondBox.SiftTuples.BrunScale

/-!
# Numerical readiness of all forbidden-prime sieve applications
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open Real

/-- A testable condition involving only logarithms of the length,
the number of primes, their reciprocal sum and the chosen order. -/
structure SieveInterval.Ready (I : SieveInterval) (L A : ℝ) : Prop where
  length : 0 < I.H
  truncation : 2 * (∑ p ∈ I.band ∪ I.extra, 2 / (p:ℝ)) + A * log L ≤ I.j * log 2
  rounding : log 2 + I.j * log (1 + 2 * ((I.band ∪ I.extra).card:ℝ)) +
    A * log L ≤ log I.H

theorem SieveInterval.ready_cost {I : SieveInterval} {L A : ℝ} (hL : 0 < L)
    (h : I.Ready L A) : I.cost ≤ 2 * I.H * L ^ (-A) :=
  interval_log_saving (by norm_num) (by positivity) le_rfl h.length
    (by positivity) hL h.truncation h.rounding

local instance : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)

theorem band_accuracy {ρ : Type*} [Fintype ρ] (D : BandPlan ℕ ρ) (K : ℕ)
    (hb : D.B = band) {T C R L A ε : ℝ}
    (ht : 0 < T) (hC : 0 < C) (hR : 0 ≤ R) (hr : R/T ≤ C/2)
    (hm : MertensInput C R T) (hs : ∀ j ∈ univ.biUnion D.L, T ≤ (2:ℝ)^j)
    (hsum : 2 * (3 * R / C) / T ≤ 1/2)
    (hL : 0 < L) (hcost : ∀ U ∈ D.choices K, (D.interval U).Ready L A)
    (he : 2 * L ^ (-A) ≤ ε * (1/2:ℝ) ^ (univ.biUnion D.L).card) :
    D.Accuracy K ε := by
  constructor
  · refine ⟨bandRate C R, ?_, (band_rates_sum ht hC hR _ hs).trans hsum⟩
    intro j hj
    rw [hb]
    exact band_rate ht hC hR hr hm (hs j hj)
  intro U hu
  have hx := hcost U hu
  refine (SieveInterval.ready_cost hL hx).trans ?_
  rw [mul_comm 2, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left he hx.length.le

end BeyondBox.SiftTuples
