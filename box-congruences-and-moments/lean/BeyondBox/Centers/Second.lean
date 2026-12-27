module

public import BeyondBox.Centers.Level
public import BeyondBox.SelbergArc.Variance

/-!
# The ordinary second moment from a single full-length block
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Centers

variable {α θ μ A B C L U V X Y W p s u y x t β δ ε κ K a b : ℝ}
variable {d h i j k m n q w N M R D T E : ℕ}

variable {ι : Type*} [DecidableEq ι] {S : ℕ → Finset ι} {ξ : ι → ℝ}

theorem second_of_level (h : FrequencyWeights.LevelMoment S ξ μ) (h₀ : S 0 = ∅) :
    SelbergArc.SecondMoment S ξ μ := by
  intro θ hθ hθ' ε hε
  obtain ⟨C,hC,hc⟩ := h θ hθ hθ' ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with N hn m hm
  simpa only [sum_range_one,zero_add,zero_mul,one_mul,h₀,Finset.sdiff_empty]
    using hn m hm 1 N (one_mul N)

theorem Admissible.second (ha : Admissible S ξ μ) (h₀ : S 0 = ∅) :
    SelbergArc.SecondMoment S ξ μ :=
  second_of_level ha.level h₀

theorem difference_zero : index 0 = ∅ := by
  ext z
  simp only [Spectrum.index_mem,notMem_empty,iff_false]
  omega

theorem product_zero (A C : ℝ) : boxes A C 0 = ∅ := by
  simp [boxes_eq,segmentN]

end Centers

end BeyondBox.Pairs
