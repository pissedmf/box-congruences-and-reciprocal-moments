module

public import BeyondBox.Obstruction.Precision

/-!
# Both behaviors at the threshold have the full critical dimension from below
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

def boundarySet (t : ℝ) (yes : Bool) :=
  {x ∈ Set.Icc (0:ℝ) 1 | Irrational x ∧ exponent x = nu t ∧ below x t ∧ above x t ∧
    (if yes then lawAt x t else ¬Centered x t)}

theorem frequent_member (ht : 0 < t) (ht' : t < 2) (yes : Bool)
    (hx : x ∈ frequentSet (precision t k)) (hb : below x t)
    (hs : if yes then lawAt x t else ¬Centered x t) : x ∈ boundarySet t yes := by
  have hl := precision_type hx.2.2
  exact ⟨⟨hx.1.1.le,hx.1.2.le⟩,hx.2.1,hl.exact ht ht' hb,hb,hl.above ht,hs⟩

theorem below_ae (ht' : t < 2) :
    ∀ᵐ x ∂(μH[dim t] : Measure ℝ), x ∈ Set.Ico (0:ℝ) 1 → below x t := by
  have he (q : ℚ) : ∀ᵐ x ∂(μH[dim t] : Measure ℝ), x ∈ Set.Ico (0:ℝ) 1 →
      (0:ℝ) < q → (q:ℝ) < t → Uniform x q := by
    by_cases h : (0:ℝ) < q ∧ (q:ℝ) < t
    · have hm := comparison (dim_pos h.1) (dim_mono h.1 h.2)
      filter_upwards [ae_mono hm (power h.1 (h.2.trans ht'))] with x hx hu _ _
      exact hx hu
    exact Eventually.of_forall fun _ _ ha hb => False.elim (h ⟨ha,hb⟩)
  filter_upwards [ae_all_iff.mpr he] with x hx hu s hs hl
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hl
  exact ((hx q hu (hs.trans hq) hq').mono hq.le).law hs

theorem lower_boundary (h : RationalTransfer) (ht : 0 < t) (ht' : t < 2) (yes : Bool) :
    ENNReal.ofReal (dim t) ≤ dimH (boundarySet t yes) := by
  cases yes
  · refine logMass_lower (k:=0) (dim_pos ht) ?_
    have hb := ae_mono (logMass_le (dim_pos ht) 0) (below_ae ht')
    refine fun hz => h.precision_mass ht ht' 0 (nonpos_iff_eq_zero.mp (le_trans (measure_mono_ae ?_) hz.le))
    filter_upwards [hb] with x hx hx'
    refine frequent_member ht ht' false hx' (hx ⟨hx'.1.1.le,hx'.1.2⟩) ?_
    have hf := hx'.2.2
    rw [precision_zero] at hf
    exact obstruction ht ht' hf
  · refine logMass_lower (k:=6) (dim_pos ht) ?_
    refine fun hz => h.precision_mass ht ht' 6 (nonpos_iff_eq_zero.mp (le_trans (measure_mono_ae ?_) hz.le))
    rw [logMass_six]
    filter_upwards [power ht ht'] with x hx hx'
    have hf := hx ⟨hx'.1.1.le,hx'.1.2⟩
    exact frequent_member ht ht' true hx' (fun _ hs hl => (hf.mono hl.le).law hs) (hf.law ht)

end Spectrum

end BeyondBox.Pairs
