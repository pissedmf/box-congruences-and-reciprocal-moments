module

public import BeyondBox.LocalAssembly.Setup
public import BeyondBox.MarkedComparison.Main
public import BeyondBox.LocalTitchmarsh.Matching

/-!
# Two kernels from one search, including the reserve ordering
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.MarkedComparison BeyondBox.MarkedThreshold Real

variable {ι : Type*} [Fintype ι] [Nonempty ι] {Q X k f r : ℕ} {I : ι → Segment}
  {M α : ι → ℝ} {D L η ρ : ℝ} {s : ℤ} {γ : Type*}

abbrev Cells (Q : ℕ) (I : ι → Segment) (B : Layout ι) (k : ℕ) (γ : Type*) :=
  ∀ u : ↥(B.search (k+1)).tags, Partition.Intervals (axes Q I)
    ((B.search (k+1)).coord u.val.1) γ

structure Valid {B : Layout ι} (C : Cells Q I B k γ) (L : ℝ) (f : ℕ) : Prop where
  card : ∀ u y, (((C u).cells y).card:ℝ) ≤ L^f
  upper : ∀ u y, ∀ c ∈ (C u).cells y,
    (C u).upper y c ≤ right Q I ((B.search (k+1)).coord u.val.1)

namespace Setup

variable (z : Setup Q X I M α s D L ρ η) (k : ℕ)
  (C : Cells Q I (layout X L ρ η α) k γ)

def atlas (b : Bool) :=
  Layout.records (D := layout X L ρ η α) (slots k) C (z.e.cartesian z.h z.hl)
    (Slot.block ι b)

theorem faithful (b : Bool) : (z.atlas k C b).faithful :=
  Search.canonical_faithful _ _ _ _

theorem fixed (b : Bool) : ∀ u ∈ (z.atlas k C b).index,
    ((layout X L ρ η α).search (k+1)).coord ((z.atlas k C b).tag u).1 ≠ none :=
  fun _ _ => Layout.excludes_modulus _ _

theorem success : Success (kernel (z.atlas k C false))
    (firstMiss Q I (layout X L ρ η α) (k+1)) := by
  refine ⟨fun t b => (z.atlas k C false).nonneg _ b, fun t => ?_⟩
  simp only [firstMiss, mem_filter, mem_univ, true_and]
  exact Layout.records_primary (D := layout X L ρ η α) (slots k) C (z.e.cartesian z.h z.hl) t.val

theorem reserve (t : State Q I) : ∑ b, kernel (z.atlas k C true) t b =
    if t ∈ firstMiss Q I (layout X L ρ η α) (k+1) \
        bothMiss Q I (layout X L ρ η α) (k+1) then 1 else 0 := by
  simp only [firstMiss, bothMiss, mem_sdiff, mem_filter, mem_univ, true_and]
  exact Layout.records_reserve (D := layout X L ρ η α) (slots k) C (z.e.cartesian z.h z.hl) t.val

theorem comparison (h : MarkedBound γ (layout X L ρ η α) (z.e.cartesian z.h z.hl) L k f r)
    (hc : Valid C L f) (b : Bool) :
    recordNorm (kernel (z.atlas k C b)) (μ s) (ν s) ≤ 15 * X / L^r := by
  unfold recordNorm
  simp_rw [model_identity z.h.modulus z.e.hs]
  exact h C hc.card hc.upper (Slot.block ι b)

end Setup

end BeyondBox.LocalAssembly
