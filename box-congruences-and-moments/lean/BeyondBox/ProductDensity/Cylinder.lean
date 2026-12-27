module

public import BeyondBox.ProductDensity.Products
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Compactness and tail control on each cylinder
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Classical

namespace BeyondBox.ProductDensity

variable {D : Type*} [Fintype D] (val : D ↪ ℝ) (diff : Bool)

def digitBound : ℝ := ∑ d : D, |val d|

theorem digitBound_nonneg : 0 ≤ digitBound val :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem le_digitBound (d : D) : |val d| ≤ digitBound val :=
  Finset.single_le_sum (f := fun e ↦ |val e|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ d)

variable {P : ℕ → ℝ}

def majorant (P : ℕ → ℝ) (i : ℕ) : ℝ := digitBound val * (|P i| + |P (i+1)|)

theorem majorant_summable (hP : Summable P) : Summable (majorant val P) :=
  (hP.abs.add ((summable_nat_add_iff 1).mpr hP.abs)).mul_left _

theorem term_bound (P : ℕ → ℝ) (d : ℕ → D) (n : ℕ) :
    ‖val (d n) * weight diff P n‖ ≤ majorant val P n := by
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul (le_digitBound _ _) ?_ (abs_nonneg _) (digitBound_nonneg val)
  cases diff
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact abs_sub _ _

theorem projected_summable (hP : Summable P) (d : ℕ → D) :
    Summable (fun i ↦ val (d i) * weight diff P i) :=
  Summable.of_norm_bounded (majorant_summable val hP) (term_bound val diff P d)

/-- Compactness is deterministic once the products are summable. -/
theorem compact_range (hP : Summable P) : IsCompact (range (project val diff P)) := by
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  apply isCompact_range
  have hv : Continuous val := continuous_of_discreteTopology
  exact continuous_tsum (fun i ↦ (hv.comp (continuous_apply i)).mul continuous_const)
    (majorant_summable val hP) (fun i d ↦ term_bound val diff P d i)

section

variable [MeasurableSpace D] [MeasurableSingletonClass D]

theorem support_law_subset (ν : Measure (ℕ → D)) (hP : Summable P) :
    (law val ν diff P).support ⊆ range (project val diff P) := by
  have hc := compact_range val diff hP
  apply Measure.support_subset_of_isClosed hc.isClosed
  exact (ae_map_iff (measurable_project val diff P).aemeasurable hc.measurableSet).mpr
    (ae_of_all _ fun d ↦ mem_range_self _)

theorem compact_support_law (ν : Measure (ℕ → D)) (hP : Summable P) :
    IsCompact (law val ν diff P).support :=
  (compact_range val diff hP).of_isClosed_subset Measure.isClosed_support
    (support_law_subset val diff ν hP)

theorem ae_compact_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : Multiplier μ) (v : D ↪ ℝ)
    (ν : Measure (ℕ → D)) (diff : Bool) :
    ∀ᵐ P ∂environment μ, IsCompact (law v ν diff P).support :=
  h.summable.mono fun _ hP ↦ compact_support_law v diff ν hP

end

private theorem majorant_tail (hP : Summable P) (k : ℕ) :
    (∑' i, majorant val P (i+k)) ≤ 2 * digitBound val * tailSize P k := by
  have ha : Summable (fun i ↦ |P (i+k)|) := (summable_nat_add_iff k).mpr hP.abs
  have hb : Summable (fun i ↦ |P (i+k+1)|) := by
    simpa only [Nat.add_right_comm _ 1 k] using (summable_nat_add_iff 1).mpr ha
  have ht : (∑' i, |P (i+k+1)|) ≤ tailSize P k := by
    have he := ha.tsum_eq_zero_add
    simp only [Nat.add_right_comm _ 1 k] at he
    unfold tailSize
    rw [he]
    exact le_add_of_nonneg_left (abs_nonneg _)
  unfold majorant
  rw [tsum_mul_left, ha.tsum_add hb]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht)
    (digitBound_nonneg val)).trans (le_of_eq ?_)
  unfold tailSize
  ring

def center (P : ℕ → ℝ) {k : ℕ} (w : Fin k → D) : ℝ :=
  ∑ i : Fin k, val (w i) * weight diff P i

def cell (P : ℕ → ℝ) {k : ℕ} (w : Fin k → D) : Set ℝ :=
  Icc (center val diff P w - 2 * digitBound val * tailSize P k)
    (center val diff P w + 2 * digitBound val * tailSize P k)

theorem cell_contains (hP : Summable P) {k : ℕ} (w : Fin k → D) {d : ℕ → D}
    (hd : d ∈ cyl k w) : project val diff P d ∈ cell val diff P w := by
  have he : center val diff P w = ∑ i ∈ Finset.range k, val (d i) * weight diff P i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ val (d i) * weight diff P i)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hd i]
  have htail := (tsum_of_norm_bounded
    ((summable_nat_add_iff k).mpr (majorant_summable val hP)).hasSum
    (fun i ↦ term_bound val diff P d (i+k))).trans (majorant_tail val hP k)
  rw [Real.norm_eq_abs, abs_le] at htail
  unfold cell project
  rw [he, ← (projected_summable val diff hP d).sum_add_tsum_nat_add k, mem_Icc]
  constructor <;> linarith

theorem range_covered (hP : Summable P) (k : ℕ) :
    range (project val diff P) ⊆ ⋃ w : Fin k → D, cell val diff P w := by
  rintro _ ⟨d,rfl⟩
  exact mem_iUnion.mpr ⟨fun i ↦ d i, cell_contains val diff hP _ (d := d) (fun _ ↦ rfl)⟩

end BeyondBox.ProductDensity
