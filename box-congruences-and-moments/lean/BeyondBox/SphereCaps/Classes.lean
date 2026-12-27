module

public import BeyondBox.SphereCaps.Comparison
public import BeyondBox.SphereCaps.Weil

/-!
# Adjunction and the linear systems on the resolution
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments.Geometry BeyondBox.SphereBands
open scoped Classical

namespace BeyondBox.SphereCaps

/-- The codimension of the smooth centre minus one. -/
def blowupOrder (t : ℕ) : ℤ := (3 * (t : ℤ) - 1 - ((t : ℤ) - 1)) - 2 - 1

theorem blowup_cast (t : ℕ) : (blowupOrder t : ℝ) = diagonalOrder t := by
  simp [blowupOrder,diagonalOrder]

/-- Divisor-class identities on a resolution, pulled back to the final model.
The equations are those of a complete intersection of quadrics, followed
by the nested cone charts and the blowup of the diagonal. -/
structure Classes {Y : Datum} (H : HeightGroup Y) (t : ℕ) where
  hyperplane : H.Cl
  diagonal : H.Cl
  differences : H.Cl
  ambient : H.Cl
  base : H.Cl
  resolved : H.Cl
  canonical : H.Cl
  residual : Residual
  F : Fin residual.r → H.Cl
  effective : ∀ i, H.effective (F i)
  projective : ambient = (-(3 * (t : ℤ))) • hyperplane
  completeIntersection : base = ambient + ∑ _ : Fin (t-1), (2 : ℤ) • hyperplane
  charts : resolved = base + ∑ i, residual.weight i • F i
  blowup : canonical = resolved + blowupOrder t • diagonal
  linearSystem : hyperplane = differences + diagonal

namespace Classes

variable {Y : Datum} {H : HeightGroup Y} {t : ℕ} (X : Classes H t)

theorem canonical_class (ht : 1 ≤ t) :
    X.canonical = canonicalDegree 3 t • X.hyperplane + blowupOrder t • X.diagonal +
      ∑ i, X.residual.weight i • X.F i := by
  rw [X.blowup,X.charts,add_right_comm,X.completeIntersection,X.projective,
    ← Finset.sum_smul,← add_smul]
  have he : -(3 * (t : ℤ)) + ∑ _ : Fin (t-1), (2 : ℤ) = canonicalDegree 3 t := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub ht]
    unfold canonicalDegree
    push_cast
    ring
  rw [he]

/-- The only simultaneous generic height control required by the argument
follows from the divisor identities, effectivity, and Weil representatives. -/
theorem generic_control (ht : 1 ≤ t) {h d : Y.Point → ℝ}
    (hh : H.represents X.hyperplane h) (hd : H.represents X.differences d)
    (hk : H.represents X.canonical Y.canonical) (A : ℝ) :
    ∃ (e : Y.Point → ℝ) (f : Y.Point → Fin X.residual.r → ℝ) (C : ℝ), A ≤ C ∧
      ∀ᶠ y in Y.generic, h y - d y - C ≤ e y ∧ (∀ i, 0 ≤ f y i) ∧
        (canonicalDegree 3 t : ℝ) * h y + diagonalOrder t * e y +
          (∑ i, (X.residual.weight i : ℝ) * f y i) - C ≤ Y.canonical y := by
  obtain ⟨e,he⟩ := H.exists_height X.diagonal
  obtain ⟨B,hb⟩ := H.moving_part hh hd he X.linearSystem
  obtain ⟨f,D,hf⟩ := H.decomposition _ _ hh he hk _ _ X.effective (X.canonical_class ht)
  let C := max A (max B D)
  have hB : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hD : D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨e,f,C,le_max_left _ _,?_⟩
  filter_upwards [hb,hf] with y hy hz
  rw [blowup_cast] at hz
  exact ⟨(sub_le_sub_left hB _).trans hy,hz.1,(sub_le_sub_left hD _).trans hz.2⟩

end Classes

end BeyondBox.SphereCaps
