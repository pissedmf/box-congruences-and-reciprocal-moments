module

public import BeyondBox.FieldProducts.Joint
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Norm

/-!
# Real coordinates for integral roots in a varying number field
-/

@[expose] public section

noncomputable section

open Finset Function NumberField
open scoped Classical

namespace BeyondBox.FieldProducts


/-- The field has d embeddings, including both members of each complex pair. -/
def Ranked (d : ℕ) (E : Inside) : Prop := NumberField E ∧ Module.finrank ℚ E = d

namespace Ranked

variable {d : ℕ} {E : Inside}

def enumeration (h : Ranked d E) : Fin d ≃ (E →+* ℂ) :=
  let : NumberField E := h.1
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, NumberField.Embeddings.card, h.2])

def twin (h : Ranked d E) (j : Fin d) : Fin d :=
  h.enumeration.symm (ComplexEmbedding.conjugate (h.enumeration j))

theorem twin_twice (h : Ranked d E) : Involutive h.twin := by
  intro j
  unfold twin
  rw [Equiv.apply_symm_apply, ComplexEmbedding.involutive_conjugate E _, Equiv.symm_apply_apply]

end Ranked

def imageAt (d : ℕ) {E : Inside} (z : 𝓞 E) (j : Fin d) : ℂ :=
  if h : Ranked d E then h.enumeration j (z : E) else 0

/-- Keep one real coordinate per embedding. For a pair, the smaller
index records the real part and the larger index the imaginary part. -/
def coordinate (d : ℕ) {E : Inside} (z : 𝓞 E) (j : Fin d) : ℝ :=
  if h : Ranked d E then
    if j ≤ h.twin j then (imageAt d z j).re else (imageAt d z j).im
  else 0

variable {d : ℕ} {E L : Inside}

theorem coordinate_bound (h : Ranked d E) (z : 𝓞 E) (j : Fin d) :
    |coordinate d z j| ≤ ‖h.enumeration j (z : E)‖ := by
  rw [coordinate, dite_eq_left h, imageAt, dite_eq_left h]
  split
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

private theorem conjugate_re (h : Ranked d E) (z : 𝓞 E) (j : Fin d) :
    (imageAt d z (h.twin j)).re = (imageAt d z j).re := by
  simp [imageAt, h, Ranked.twin]

private theorem conjugate_im (h : Ranked d E) (z : 𝓞 E) (j : Fin d) :
    (imageAt d z (h.twin j)).im = -(imageAt d z j).im := by
  simp [imageAt, h, Ranked.twin]

theorem coordinate_control (d : ℕ) (he : E = L) (x : 𝓞 E) (y : 𝓞 L) (j : Fin d) :
    ∃ i i', ‖imageAt d x j - imageAt d y j‖ ≤
      |coordinate d x i - coordinate d y i| + |coordinate d x i' - coordinate d y i'| := by
  subst L
  by_cases h : Ranked d E
  · have hre : ∃ i, |(imageAt d x j).re - (imageAt d y j).re| =
        |coordinate d x i - coordinate d y i| := by
      by_cases hj : j ≤ h.twin j
      · exact ⟨j, by simp [coordinate, h, hj]⟩
      have hs : h.twin j ≤ h.twin (h.twin j) := by
        rw [h.twin_twice j]
        exact (lt_of_not_ge hj).le
      exact ⟨h.twin j, by simp [coordinate, h, hs, conjugate_re]⟩
    have him : ∃ i, |(imageAt d x j).im - (imageAt d y j).im| ≤
        |coordinate d x i - coordinate d y i| := by
      rcases lt_trichotomy j (h.twin j) with hj | hj | hj
      · have hs : ¬h.twin j ≤ h.twin (h.twin j) := by
          rw [h.twin_twice j]
          exact hj.not_ge
        refine ⟨h.twin j, ?_⟩
        simp only [coordinate, dite_eq_left h, ite_eq_right hs, conjugate_im]
        rw [neg_sub_neg, abs_sub_comm]
      · have hx := conjugate_im h x j
        have hy := conjugate_im h y j
        rw [← hj] at hx hy
        refine ⟨j, ?_⟩
        rw [show (imageAt d x j).im - (imageAt d y j).im = 0 by linarith, abs_zero]
        exact abs_nonneg _
      · exact ⟨j, by simp [coordinate, h, hj.not_ge]⟩
    obtain ⟨i, hi⟩ := hre
    obtain ⟨i', hi'⟩ := him
    refine ⟨i, i', (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
    rw [Complex.sub_re, Complex.sub_im, hi]
    exact add_le_add le_rfl hi'
  · exact ⟨j, j, by simp [imageAt, coordinate, h]⟩

/-- Integral differences have nonzero integral norm. -/
theorem embedded_difference (he : E = L) (h : Ranked d E) (x : 𝓞 E) (y : 𝓞 L)
    (hne : ((x : E) : Closure) ≠ ((y : L) : Closure)) :
    1 ≤ ∏ j, ‖imageAt d x j - imageAt d y j‖ := by
  subst L
  have : NumberField E := h.1
  have hn : x - y ≠ 0 := sub_ne_zero.mpr (fun e ↦ hne (by rw [e]))
  have hs : (∏ j, ‖imageAt d x j - imageAt d y j‖) =
      ‖algebraMap ℚ ℂ (Algebra.norm ℚ ((x - y : 𝓞 E) : E))‖ := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod]
    refine Fintype.prod_equiv (h.enumeration.trans (RingHom.equivRatAlgHom E ℂ)) _ _ ?_
    intro j
    simp only [imageAt, dite_eq_left h, Equiv.trans_apply, RingHom.equivRatAlgHom_apply,
      RingHom.toRatAlgHom_apply, RingOfIntegers.coe_eq_algebraMap, map_sub]
  rw [hs, ← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hn)

end BeyondBox.FieldProducts
