module

public import BeyondBox.RankStrata.Data
public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# A divisibility profile and its exact strata
-/

@[expose] public section

noncomputable section

open Polynomial MeasureTheory
open scoped Classical

namespace BeyondBox.RankStrata


/-- The cylinder tests mean that the square of the index divides the form.
The reference measure is unnormalised primitive Haar measure. -/
structure Profile (U : Type) [MeasurableSpace U] (f : ℤ[X]) (n : ℕ) (ν : Measure U) where
  test : ℕ → Set U
  measurable : ∀ d, MeasurableSet (test d)
  zero : test 0 = ∅
  one : test 1 = Set.univ
  mono : ∀ d k : ℕ, d ∣ k → test k ⊆ test d
  join : ∀ d k : ℕ, test d ∩ test k ⊆ test (d.lcm k)
  mass : ∀ m k : ℕ, m*k ≠ 0 → ν.real (test (m*k)) = GranvilleCount.planeDensity .all f n m k

namespace Profile

variable {U : Type} [MeasurableSpace U] {f : ℤ[X]} {n : ℕ} {ν : Measure U}
    (P : Profile U f n ν)

def stratum (t : ℕ) : Set U :=
  if t = 0 then ∅ else ⋂ d : ℕ, if d ∣ t then P.test d else (P.test d)ᶜ

def restrict (t : ℕ) : Measure U := ν.restrict (P.stratum t)

@[simp] theorem stratum_zero : P.stratum 0 = ∅ := by simp [stratum]

theorem stratum_measurable (t : ℕ) : MeasurableSet (P.stratum t) := by
  unfold stratum
  split
  · exact MeasurableSet.empty
  refine MeasurableSet.iInter fun d => ?_
  split
  · exact P.measurable _
  · exact (P.measurable _).compl

theorem stratum_iff {t : ℕ} {x : U} :
    x ∈ P.stratum t ↔ t ≠ 0 ∧ ∀ d : ℕ, x ∈ P.test d ↔ d ∣ t := by
  by_cases ht : t = 0
  · simp [ht]
  rw [stratum, ite_eq_right ht, Set.mem_iInter, and_iff_right ht]
  apply forall_congr'
  intro d
  by_cases hd : d ∣ t <;> simp [hd]

theorem test_iff {t d : ℕ} {x : U} (hx : x ∈ P.stratum t) : x ∈ P.test d ↔ d ∣ t :=
  (P.stratum_iff.mp hx).2 d

theorem disjoint : Pairwise (Function.onFun Disjoint P.stratum) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hi hj => hij (Nat.dvd_antisymm ?_ ?_)
  · exact (P.test_iff hj).mp ((P.test_iff hi).mpr (dvd_refl _))
  · exact (P.test_iff hi).mp ((P.test_iff hj).mpr (dvd_refl _))

end Profile
end BeyondBox.RankStrata
