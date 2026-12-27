module

public import BeyondBox.Centers.First
public import BeyondBox.FrequencyWeights.LevelMoment

/-!
# Fourier moments for all equal-length block decompositions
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

theorem Admissible.level (ha : Admissible S ξ μ) : FrequencyWeights.LevelMoment S ξ μ := by
  intro θ hθ hθ' ε hε
  obtain ⟨A,D,h⟩ := ha θ hθ hθ'
  have hd := h.dim
  have hf := h.factor_bound
  obtain ⟨C,hC,hc⟩ := controlled_losses hε hd
  refine ⟨233530*C*D^2*factor θ A D^2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN m hm q n heq
  obtain ⟨B,hl,hb,he⟩ := hc N m hN (seg.mp hm).2
  have hx := h.level_bound (seg.mp hm).1 hN hl hb q n heq
  simp only [chunk,← Nat.succ_mul] at hx
  refine hx.trans ?_
  rw [he,mul_assoc (233530*_)]
  refine (mul_le_mul_of_nonneg_left (squared_scale hf hN m) (by positivity :
    0 ≤ 233530*(C*(N:ℝ)^ε))).trans_eq ?_
  ring

end Centers

end BeyondBox.Pairs
