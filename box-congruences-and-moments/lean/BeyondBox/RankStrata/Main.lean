module

public import BeyondBox.RankStrata.Discrete
public import BeyondBox.RankStrata.Measure

/-!
# The exact square-part masses of primitive Haar vectors
-/

@[expose] public section

noncomputable section

open Polynomial MeasureTheory BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankStrata.Profile


open scoped ENNReal

variable {U : Type} [MeasurableSpace U] {f : ℤ[X]} {n : ℕ} {ν : Measure U}
    [IsFiniteMeasure ν] (P : Profile U f n ν)

theorem distribution (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree + 1)
    (h : ComplexSimple f) (m k : ℕ) (hmk : m*k ≠ 0) :
    HasSum (fun t => if m*k ∣ t then (P.restrict t).real Set.univ else 0)
      (planeDensity .all f n m k) := by
  let V (t : ℕ) := if m*k ∣ t then P.restrict t else 0
  have he : ν (P.test (m*k)) = ∑' t, V t Set.univ := by
    have hv : ν.restrict (P.test (m*k)) = Measure.sum V := P.sum_restrict hd hd' h _
    rw [← Measure.sum_apply V MeasurableSet.univ, ← hv, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
  have ht : (∑' t, V t Set.univ) ≠ ∞ := he ▸ measure_ne_top ν (P.test (m*k))
  have hs := ENNReal.hasSum_toReal ht
  rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top ht), ← he] at hs
  rw [← P.mass m k hmk]
  refine hs.congr_fun fun t => ?_
  by_cases hdiv : m*k ∣ t <;> simp [V, hdiv, Measure.real]

def massData (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree + 1) (h : ComplexSimple f) :
    Mass f n :=
  ofDistribution hd hd' h (fun t => (P.restrict t).real Set.univ)
    (by simp [restrict]) (fun _ => measureReal_nonneg) (P.distribution hd hd' h)

end BeyondBox.RankStrata.Profile
