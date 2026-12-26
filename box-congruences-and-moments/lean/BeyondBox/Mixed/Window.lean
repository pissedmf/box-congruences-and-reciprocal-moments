module

public import BeyondBox.Mixed.Weights

/-!
# The row pattern determines a single sparse window

All feasible weights use the same down-set. It depends on the zero
pattern, with no dependence on the remaining coefficients.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial Matrix BoxMoments
open scoped Classical

namespace BeyondBox.Mixed

variable {ι σ F L : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
  [Field F] [Field L] {M : Matrix σ ι F} {b : σ → F} {t : F}

def window (M : Matrix σ ι F) :=
  (BoxMoments.Grid.simplex ι (Fintype.card σ)).filter (fun e =>
    ∀ θ, (∀ j, 0 ≤ θ j) → ∀ g, Rows M θ g → weight θ e ≤ ∑ i, g i)

theorem supported (b : σ → F) (t : F) :
    BoxMoments.Grid.Supported (window M) (equation M b t) := by
  rw [Curves.supported_iff]
  intro e he
  refine mem_filter.mpr ⟨Curves.supported_iff.mp
    (BoxMoments.Grid.simplex_supported (degree _ _ _)) e he,?_⟩
  exact fun _ _ _ hg => low_equation hg b t e he

theorem hit (h : Full M) (j : ι) : ∃ i, M i j ≠ 0 := by
  by_contra! hz
  have h0 : M *ᵥ Pi.single j 1 = 0 := by
    rw [mulVec_single_one]
    exact funext fun i => hz i
  have he := congrFun (injective h (h0.trans (mulVec_zero _).symm)) j
  simp at he

theorem down (h : Full M) : Path.Window (window M) := by
  constructor
  · intro e he f hf
    obtain ⟨hs,hw⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨BoxMoments.Grid.mem_simplex.mpr
      ((sum_le_sum (fun i _ => hf i)).trans (BoxMoments.Grid.mem_simplex.mp hs)),?_⟩
    exact fun θ ht g hg => (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hf j)) (ht j)).trans (hw θ ht g hg)
  · intro j
    obtain ⟨i,hi⟩ := hit h j
    have hs : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨i⟩
    refine mem_filter.mpr ⟨(BoxMoments.Grid.simplex_window hs).axes _,?_⟩
    intro θ _ g hg
    simpa [weight,Pi.single_apply] using
      (hg.2 i j hi).trans (single_le_sum (f := g) (fun l _ => hg.1 l) (mem_univ i))

theorem admissible {θ : ι → ℝ} {g : σ → ℝ} (ht : ∀ i, 0 ≤ θ i)
    (hg : Rows M θ g) (hb : ∑ i, g i ≤ 1) : Sparse.Admissible (window M) θ :=
  ⟨ht,fun _ he => ((mem_filter.mp he).2 θ ht g hg).trans hb⟩

end BeyondBox.Mixed
