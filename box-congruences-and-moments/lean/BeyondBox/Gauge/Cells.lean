module

public import BeyondBox.Spectrum.Geometric

/-!
# Equal cells cover an arbitrary set of coefficients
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

variable {S B : Set ℝ}

def cell (M i : ℕ) := Set.Ico ((i:ℝ)/M) (((i:ℝ)+1)/M)

def busy (M : ℕ) (S : Set ℝ) := (range M).filter fun i => (S ∩ cell M i).Nonempty

theorem cells (hm : 0 < M) (hs : S ⊆ Set.Ico 0 1) :
    S ⊆ ⋃ i ∈ busy M S, cell M i := by
  intro x hx
  obtain ⟨hl,hu⟩ := hs hx
  have hp : 0 < (M:ℝ) := by positivity
  let i := ⌊x*M⌋₊
  have he : x ∈ cell M i := by
    rw [cell,Set.mem_Ico,div_le_iff₀ hp,lt_div_iff₀ hp]
    exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have hi : i < M := (Nat.floor_lt (by positivity : 0 ≤ x*M)).mpr (by nlinarith)
  exact Set.mem_iUnion₂.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,x,hx,he⟩,he⟩

theorem cell_diam (M i : ℕ) : Metric.ediam (cell M i) = ENNReal.ofReal (1/(M:ℝ)) := by
  rw [cell,Real.ediam_Ico,← sub_div,add_sub_cancel_left]

theorem cell_length (M i : ℕ) : volume.real (cell M i) = 1/(M:ℝ) := by
  rw [cell,Real.volume_real_Ico,← sub_div,add_sub_cancel_left,max_eq_left (by positivity)]

theorem disjoint_cells (M : ℕ) (s : Finset ℕ) : Set.PairwiseDisjoint (s:Set ℕ) (cell M) := by
  intro i _ j _ hn
  rw [Function.onFun,cell,cell,Set.Ico_disjoint_Ico]
  rcases lt_or_gt_of_ne hn with h | h
  · exact (min_le_left ..).trans ((div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt h : (i:ℝ)+1 ≤ j) (Nat.cast_nonneg M)).trans
      (le_max_right ..))
  exact (min_le_right ..).trans ((div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_of_lt h : (j:ℝ)+1 ≤ i) (Nat.cast_nonneg M)).trans
    (le_max_left ..))

theorem busy_count (hm : 0 < M) (hr : 1/(M:ℝ) ≤ r)
    (hb : ∀ x ∈ S, ∀ y, |x-y| ≤ r → y ∈ B) :
    ((busy M S).card:ℝ) * (1/M) ≤ law.real B := by
  have hp : 0 < (M:ℝ) := by positivity
  have he : (⋃ i ∈ busy M S, cell M i) ⊆ B ∩ Set.Ico 0 1 := by
    intro y hy
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨hi,x,hx,ha⟩ := mem_filter.mp hi
    have hi' : (i:ℝ)+1 ≤ M := by exact_mod_cast mem_range.mp hi
    refine ⟨hb x hx y ?_,(show 0 ≤ (i:ℝ)/M by positivity).trans h.1,
      h.2.trans_le ((div_le_one hp).mpr hi')⟩
    rw [abs_le]
    have hh : ((i:ℝ)+1)/M - i/M ≤ r := by rwa [← sub_div,add_sub_cancel_left]
    constructor <;> linarith [ha.1,ha.2,h.1,h.2]
  have hl := measureReal_mono (μ:=volume) he
    (measure_ne_top_of_subset Set.inter_subset_right (by finiteness))
  rw [← law_real,measureReal_biUnion_finset (disjoint_cells M _)
    (fun _ _ => measurableSet_Ico) (fun _ _ => by unfold cell; finiteness)] at hl
  simpa only [cell_length,sum_const,nsmul_eq_mul] using hl

end Spectrum

end BeyondBox.Pairs
