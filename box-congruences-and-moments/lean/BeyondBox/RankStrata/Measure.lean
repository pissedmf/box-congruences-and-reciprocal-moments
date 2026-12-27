module

public import BeyondBox.RankStrata.Profile
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Almost every profinite vector has a finite exact square part
-/

@[expose] public section

noncomputable section

open Polynomial MeasureTheory BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankStrata.Profile


open scoped ENNReal

variable {U : Type} [MeasurableSpace U] {f : ℤ[X]} {n : ℕ} {ν : Measure U}
    (P : Profile U f n ν)

theorem exact_of_finite {x : U} (hx : {d | x ∈ P.test d}.Finite) :
    ∃ t, x ∈ P.stratum t := by
  have hm (d : ℕ) : d ∈ hx.toFinset ↔ x ∈ P.test d := hx.mem_toFinset
  have hn : hx.toFinset.Nonempty := ⟨1,(hm 1).mpr (by simp [P.one])⟩
  let t := hx.toFinset.max' hn
  have ht : x ∈ P.test t := (hm t).mp (Finset.max'_mem _ _)
  have nz (d : ℕ) (hd : x ∈ P.test d) : d ≠ 0 := fun h => by simp [h,P.zero] at hd
  refine ⟨t, P.stratum_iff.mpr ⟨nz t ht, fun d => ⟨fun hd => ?_,fun h => P.mono d t h ht⟩⟩⟩
  have hj := P.join d t (show x ∈ P.test d ∩ P.test t from ⟨hd,ht⟩)
  have hle : d.lcm t ≤ t := Finset.le_max' _ _ ((hm _).mpr hj)
  have hge : t ≤ d.lcm t := Nat.le_of_dvd (Nat.pos_of_ne_zero (nz _ hj))
    (Nat.dvd_lcm_right _ _)
  exact dvd_trans (Nat.dvd_lcm_left d t) (dvd_of_eq (le_antisymm hle hge))

variable [IsFiniteMeasure ν]

theorem sum_test (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree + 1) (h : ComplexSimple f) :
    (∑' t, ν (P.test t)) ≠ ∞ := by
  obtain ⟨C,hC,hc⟩ := (plane_density hd hd' h).decay (1/2) (by norm_num)
  have hp : Summable (fun t : ℕ => (t:ℝ)^(-2 + 1/2:ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hs : Summable (fun t => ν.real (P.test t)) := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ (hp.mul_left C)
    intro t
    rcases Nat.eq_zero_or_pos t with ht|ht
    · simp [ht,P.zero]
      positivity
    have ht' := hc t 1 (by simpa using ht)
    rw [← P.mass t 1 (by simpa using ht.ne'), mul_one] at ht'
    exact ht'
  have he : (∑' t, ν (P.test t)) = ∑' t, ENNReal.ofReal (ν.real (P.test t)) :=
    tsum_congr fun t => (ofReal_measureReal (measure_ne_top ν (P.test t))).symm
  rw [he]
  exact hs.tsum_ofReal_ne_top

theorem exact_ae (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree + 1) (h : ComplexSimple f) :
    ∀ᵐ x ∂ν, ∃ t, x ∈ P.stratum t :=
  (ae_finite_setOfPred_mem (P.sum_test hd hd' h)).mono (fun _ hx => P.exact_of_finite hx)

theorem sum_restrict (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree + 1) (h : ComplexSimple f)
    (d : ℕ) :
    ν.restrict (P.test d) = Measure.sum fun t => if d ∣ t then P.restrict t else 0 := by
  let S (t : ℕ) := if d ∣ t then P.stratum t else ∅
  have hsub (t : ℕ) : S t ⊆ P.stratum t := by unfold S; split <;> simp
  have hs : Pairwise (Function.onFun Disjoint S) :=
    fun i j hij => (P.disjoint hij).mono (hsub i) (hsub j)
  have hm (t : ℕ) : MeasurableSet (S t) := by
    unfold S
    split
    · exact P.stratum_measurable _
    · exact MeasurableSet.empty
  have he : P.test d =ᵐ[ν] ⋃ t, S t := by
    filter_upwards [P.exact_ae hd hd' h] with x hx
    obtain ⟨t,ht⟩ := hx
    rw [Set.mem_iUnion]
    constructor
    · intro hv
      exact ⟨t,by simpa only [S, ite_eq_left ((P.test_iff ht).mp hv)] using ht⟩
    · rintro ⟨u,hu⟩
      by_cases hdu : d ∣ u
      · exact (P.test_iff (hsub u hu)).mpr hdu
      · simp [S,hdu] at hu
  rw [Measure.restrict_congr_set he, Measure.restrict_iUnion hs hm]
  apply congrArg Measure.sum
  funext t
  by_cases hdt : d ∣ t <;> simp [S, hdt, restrict]

end BeyondBox.RankStrata.Profile
