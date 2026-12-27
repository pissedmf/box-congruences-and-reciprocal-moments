module

public import BeyondBox.WeightedDiagonal.Compare

/-!
# Weak Lang from the empty-boundary inequality and a tower of projections
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Filter BoxMoments.Geometry OAI.NumberTheory.Vojta

/-- For a positive-dimensional projective variety with dense rational
points, deleting a finite number of those points preserves density. -/
def RationallyDense (Y : FixedPair) : Prop :=
  ∀ E : Set (InteriorPoint Y.π Y.D), E.Finite →
    ∀ P : InteriorPoint Y.π Y.D → Prop,
      (∀ᶠ y in Y.datum.generic, P y) → ∃ y, y ∉ E ∧ P y

/-- Geometric height inputs for an empty-boundary model of general type. -/
structure BigCanonical (Y : FixedPair) where
  presentation : BoxMoments.Vojta.Presentation Y
  contacts : ∀ y, Y.contacts y = ∅
  c : ℝ
  cpos : 0 < c
  B : ℝ
  big : ∀ᶠ y in Y.datum.generic, c * Y.hA y ≤ Y.hKD y + B
  northcott : ∀ R : ℝ, {y | Y.hA y ≤ R}.Finite

theorem weak_rational (v : TruncatedHeightInequality) {Y : FixedPair}
    (M : BigCanonical Y) : ¬RationallyDense Y := by
  intro hd
  obtain ⟨η,hη,he⟩ := exists_rat_btwn M.cpos
  obtain ⟨Z,hz,hp,C,h⟩ := BoxMoments.Vojta.specialize v Y M.presentation η
    (by exact_mod_cast hη)
  have hv : ∀ᶠ y in Y.datum.generic,
      Y.hKD y ≤ Y.count y + (η : ℝ) * Y.hA y + C :=
    (Y.eventually_iff _).mpr ⟨Z,hz,hp,h⟩
  let R := (C + M.B) / (M.c - η)
  have bound (y : InteriorPoint Y.π Y.D) (h₁ : M.c * Y.hA y ≤ Y.hKD y + M.B)
      (h₂ : Y.hKD y ≤ Y.count y + (η : ℝ) * Y.hA y + C) : Y.hA y ≤ R := by
    have hcount : Y.count y = 0 := by
      change (∑ p ∈ Y.contacts y, Real.log (p : ℝ)) = 0
      rw [M.contacts,sum_empty]
    exact (le_div_iff₀ (sub_pos.mpr he)).mpr (by linarith only [h₁,h₂,hcount])
  have hb : ∀ᶠ y in Y.datum.generic, Y.hA y ≤ R :=
    (M.big.and hv).mono fun y hy => bound y hy.1 hy.2
  obtain ⟨y,hy,hy'⟩ := hd _ (M.northcott R) _ hb
  exact hy hy'

/-- The successive smooth models of the images in the first j conjugate
factors. The fibre is a general member of a covering family in the next
factor. The entries are dimension and Kodaira dimension. -/
structure Tower (Y : FixedPair) where
  last : ℕ
  dim : ℕ → ℕ
  kod : ℕ → ℤ
  fibreDim : ℕ → ℕ
  fibreKod : ℕ → ℤ
  first : kod 0 = dim 0
  dimension : ∀ j < last, dim (j+1) = dim j + fibreDim j
  covering : ∀ j < last, fibreKod j = fibreDim j
  viehweg : ∀ j < last, kod j = dim j → kod (j+1) = dim j + fibreKod j
  canonical : kod last = dim last → Nonempty (BigCanonical Y)

theorem Tower.top {Y : FixedPair} (T : Tower Y) : Nonempty (BigCanonical Y) := by
  apply T.canonical
  have hall : ∀ j ≤ T.last, T.kod j = T.dim j := by
    intro j hj
    induction j with
    | zero => exact T.first
    | succ j ih =>
      rw [T.viehweg j hj (ih (by omega)), T.covering j hj, T.dimension j hj, Int.natCast_add]
  exact hall T.last le_rfl

/-- The geometric input in passage to finite extensions is a dense
component of the closure of the conjugate tuples, followed by resolution
and the sequence of images. A proper subset in the Weil restriction
need not itself have proper projection. -/
structure LangBase where
  Variety : Type
  general : Variety → Prop
  dense : Variety → Prop
  restriction : ∀ X, general X → dense X →
    ∃ Y : FixedPair, RationallyDense Y ∧ Nonempty (Tower Y)

def LangBase.Weak (L : LangBase) : Prop := ∀ X, L.general X → ¬L.dense X

theorem weak_lang (v : TruncatedHeightInequality) (L : LangBase) : L.Weak := by
  intro X hX hd
  obtain ⟨Y,hy,⟨T⟩⟩ := L.restriction X hX hd
  obtain ⟨M⟩ := T.top
  exact weak_rational v M hy

end BeyondBox.WeightedDiagonal
