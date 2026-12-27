module

public import BeyondBox.FibreFamily.Swap
public import BeyondBox.FibreFamily.Special

/-!
# One of the two orientations carries the full first block
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {r : K} {m b d N : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m} {δ : ℝ}

theorem Raw.orientation (T : Raw R γ d b) (S : Special T.contact)
    (hδ : 8 ≤ δ*N) (h : δ*m < T.contact.projected S.k) :
    Nonempty (Branch (T.contact.motion 0) d N) ∨
      Nonempty (Branch (T.swap.contact.motion 0) d N) := by
  obtain ⟨j,B,_⟩ := S.large_block hδ h
  fin_cases j
  · exact Or.inl ⟨B⟩
  right
  change Nonempty (Branch (T.motion (flip 0)) d N)
  rw [flip_zero]
  exact ⟨B⟩

end BeyondBox.FibreFamily
