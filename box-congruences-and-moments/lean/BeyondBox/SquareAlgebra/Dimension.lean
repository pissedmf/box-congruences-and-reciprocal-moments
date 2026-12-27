module

public import BeyondBox.SquareAlgebra.Exclusion
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# A fixed algebraic support of dimension below the number of factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open MvPolynomial Filter

variable {s : ℕ}

abbrev EquationsByProjection (s : ℕ) :=
  (Fin s → Slot s) → MvPolynomial (Fin s) ℚ

/-- The fixed equations exclude every generic point of transcendence degree
at least s. This applies to every component of their common zero set. -/
theorem dimension_drop {P : EquationsByProjection s} (hp : ∀ i, P i ≠ 0)
    (K : Type) [Field K] [CharZero K] (z : Slot s → K)
    [Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range z)) K]
    (hz : ∀ i, aeval z (rename i (P i)) = 0) : Algebra.trdeg ℚ K < s := by
  obtain ⟨B,hB,hbasis⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range z)
  by_contra! hle
  have hc : Cardinal.mk (Fin s) ≤ Cardinal.mk B := by
    rw [Cardinal.mk_fintype, Fintype.card_fin, hbasis.cardinalMk_eq_trdeg]
    exact hle
  obtain ⟨j⟩ := (show Nonempty (Fin s ↪ B) from hc)
  have h (i : Fin s) : ∃ t, z t = (j i : K) := hB (j i).property
  choose b hb using h
  have hj : AlgebraicIndependent ℚ (z ∘ b) := by
    rw [show z ∘ b = (fun x : B => (x : K)) ∘ j from funext hb]
    exact hbasis.1.comp j j.injective
  apply hp b
  apply algebraicIndependent_iff.mp hj
  rw [← aeval_rename]
  exact hz b

/-- All the projections use the same threshold and finite list of
equations, independent of the common remainder. -/
theorem fixed_support {ok : ℝ → Triple → Prop} {C κ : ℝ} (hC : 0 < C)
    (hd : ∀ H x, ok H x → 0 < x.1) (hR : BranchSize ok)
    (hm : Models ok κ C) (hs : 0 < s) (hsl : 10 < (2-κ) * s) :
    ∃ P : EquationsByProjection s, (∀ i, P i ≠ 0) ∧
      (∀ᶠ H : ℝ in atTop, ∀ t, Powers s ok κ C H t → ∀ i, eval t (rename i (P i)) = 0) ∧
      ∀ (K : Type) [Field K] [CharZero K] (z : Slot s → K)
        [Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range z)) K],
        (∀ i, aeval z (rename i (P i)) = 0) → Algebra.trdeg ℚ K < s := by
  choose P hp he using fun i => projected_relation _ _
    (projection_exclusion hC hd hR hm hs hsl i)
  refine ⟨P,hp,?_,dimension_drop hp⟩
  filter_upwards [eventually_all.mpr he] with H h t ht i
  rw [eval_rename]
  exact h i t ht

end BeyondBox.SquareAlgebra
