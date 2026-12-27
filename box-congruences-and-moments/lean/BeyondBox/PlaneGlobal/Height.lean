module

public import BeyondBox.PlaneGlobal.Cut
public import BeyondBox.PlaneGlobal.Coordinates

/-!
# Passing the lower dimension through a digit map with one finite fibre
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments.Dimension BeyondBox.PlaneDeformation
open scoped Classical

namespace BeyondBox.PlaneGlobal

variable {k : Type} [Field k] [IsAlgClosed k] {γ : Fin 2 → ℝ} {δ : ℝ}
  (T : Frozen k (Fin 2) γ δ)

theorem image_height : T.n ≤ T.A.count + number (image T) 0 := by
  let b := number (image T) 0
  let H : Tests (image T) 0 (Fin b) := Classical.choice (minimal (image T) 0)
  let g : Fin T.A.count ⊕ Fin b → MvPolynomial (Fin T.A.vars) k :=
    Sum.elim T.A.equations fun j => aeval (observe T) (H.eqn j)
  have he (z) (j : Fin b) : eval z (g (.inr j)) = eval (tuple T z) (H.eqn j) := by
    have h := comp_aeval_apply (observe T) (aeval z) (H.eqn j)
    simp only [aeval_eq_eval] at h
    rw [← observe_eval T z]
    exact h
  have hg (j) : eval T.A.origin (g j) = 0 := by
    cases j with
    | inl i => exact T.A.fixed i
    | inr i => rw [he,origin]; exact H.initial i
  let U := {z ∈ zeroLocus k T.A.ideal | ∀ j, eval z (g j) = 0}
  have hu : U ⊆ T.A.locus := fun _ hz => ⟨hz.1,fun j => hz.2 (.inl j)⟩
  have hi : ((fun z => eval z ∘ observe T) '' U).Finite := by
    apply H.finite.subset
    rintro _ ⟨z,hz,rfl⟩
    change eval z ∘ observe T ∈ {x ∈ image T | ∀ j, eval x (H.eqn j) = 0}
    rw [observe_eval]
    exact ⟨⟨z,hu hz,rfl⟩,fun j => (he z j).symm.trans (hz.2 (.inr j))⟩
  have hs : {z ∈ zeroLocus k T.A.ideal | (∀ j, eval z (g j) = 0) ∧
      eval z ∘ observe T = eval T.A.origin ∘ observe T}.Finite := by
    apply (digit_fibre T).subset
    rintro z ⟨hz,ha,hb⟩
    rw [observe_eval,observe_eval] at hb
    exact ⟨hu ⟨hz,ha⟩,hb⟩
  have ht := T.localDimension.trans (finite_image_cut T.A.through g hg (observe T) hi hs)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ht
  exact Nat.cast_le.mp ht

end BeyondBox.PlaneGlobal
