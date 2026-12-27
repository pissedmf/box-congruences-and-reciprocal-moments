module

public import BeyondBox.Obstruction.Ranks

/-!
# The exact spectrum for both ordered and centered pair laws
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

variable {F : ℝ → ℝ → Prop}

theorem failure_bound (hf : ScaleLaw F) (ht : 0 < t) (ht' : t < 2) :
    dimH (failures F t) ≤ ENNReal.ofReal (dim t) := by
  have hu : failures F t ⊆ exceptional t ∪ {1} := by
    rintro x ⟨hx,he⟩
    rcases hx.2.eq_or_lt with h | h
    · exact Or.inr h
    exact Or.inl ⟨⟨hx.1,h⟩,fun hh => he (hf.from_all (hh.law ht))⟩
  refine (dimH_mono hu).trans ?_
  rw [dimH_union,dimH_singleton]
  exact max_le (upper_dimension ht ht') bot_le

theorem level_bound (hf : ScaleLaw F) (ht : 0 < t) (ht' : t < 2) :
    dimH (level F t) ≤ ENNReal.ofReal (dim t) := by
  have hc : ContinuousAt dim t := by
    unfold dim
    fun_prop (disch := positivity)
  refine ge_of_tendsto (ENNReal.tendsto_ofReal
    (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi t) hc)) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht')] with s hs hs'
  exact (dimH_mono (after ht hs hs')).trans (failure_bound hf (ht.trans hs) hs')

theorem boundary_dimension (h : RationalTransfer) (ht : 0 < t) (ht' : t < 2) (yes : Bool) :
    dimH (boundarySet t yes) = ENNReal.ofReal (dim t) :=
  le_antisymm ((dimH_mono ((from_boundary ordered_scale).trans
    (outcome_level ht ht'))).trans (level_bound ordered_scale ht ht')) (lower_boundary h ht ht' yes)

def Dimensions (F : ℝ → ℝ → Prop) (t : ℝ) :=
  dimH (failures F t) = ENNReal.ofReal (dim t) ∧
  dimH (level F t) = ENNReal.ofReal (dim t) ∧
  ∀ yes, dimH (outcome F t yes) = ENNReal.ofReal (dim t)

theorem ScaleLaw.dimensions (hf : ScaleLaw F) (h : RationalTransfer) (ht : 0 < t) (ht' : t < 2) :
    Dimensions F t := by
  have ho (yes) := (lower_boundary h ht ht' yes).trans (dimH_mono (from_boundary hf))
  have hl := level_bound hf ht ht'
  exact ⟨le_antisymm (failure_bound hf ht ht') ((lower_boundary h ht ht' false).trans
      (dimH_mono (fails_boundary hf))),
    le_antisymm hl ((ho true).trans (dimH_mono (outcome_level ht ht'))),
    fun yes => le_antisymm ((dimH_mono (outcome_level ht ht')).trans hl) (ho yes)⟩

/-- The two exact spectra, with the additional simultaneous conclusion on each side. -/
theorem scale_spectrum (h : RationalTransfer) (ht : 0 < t) (ht' : t < 2) :
    Dimensions Ordered t ∧ Dimensions Centered t ∧
    ∀ yes, dimH (boundarySet t yes) = ENNReal.ofReal (dim t) :=
  ⟨ordered_scale.dimensions h ht ht',centered_scale.dimensions h ht ht',
    boundary_dimension h ht ht'⟩

end Spectrum

end BeyondBox.Pairs
