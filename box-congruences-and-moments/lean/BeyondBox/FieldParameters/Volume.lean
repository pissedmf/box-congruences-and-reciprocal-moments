module

public import BeyondBox.FieldParameters.Area
public import BeyondBox.BranchFactors.Orders
public import BeyondBox.BranchFactors.Area
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Real volumes for the actual branch sublevel sets
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open MeasureTheory BranchFactors
open scoped ENNReal

namespace Volume

def domain (f : ℝ × ℝ → ℝ) (L Y : ℝ) :=
  {x | (0 < |f x| ∧ |f x| ≤ Y) ∧ height x ≤ L}

def clip (f : ℝ × ℝ → ℝ) (L : ℝ) := domain f L 1

variable {f : ℝ × ℝ → ℝ} {L : ℝ}

theorem clip_subset (f : ℝ × ℝ → ℝ) (L : ℝ) : clip f L ⊆ region f := fun _ h ↦ h.1

theorem clip_box (f : ℝ × ℝ → ℝ) (hl : 0 < L) :
    volume.real (clip f L) ≤ 4 * L ^ 2 := by
  have hs : clip f L ⊆ strip L L 0 := by
    intro x hx
    obtain ⟨hu, hv⟩ := max_le_iff.mp hx.2
    exact ⟨abs_le.mp hu, by simpa using hv⟩
  have hv := (measure_mono hs).trans_eq (strip_volume hl.le 0)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq
    (by rw [ENNReal.toReal_ofReal (by positivity)]; ring)

theorem clip_tail {e C : ℝ} (hf : volume (region f) < ∞) (hc : 0 ≤ C) (hl : 0 < L)
    (ht : volume (outside f L) ≤ ENNReal.ofReal (C * L ^ e)) :
    volume.real (region f) - volume.real (clip f L) ≤ C * L ^ e := by
  have hs : region f ⊆ clip f L ∪ outside f L := by
    intro x hx
    rcases le_total (height x) L with h | h
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hx,h⟩
  have hu : clip f L ∪ outside f L ⊆ region f :=
    Set.union_subset (clip_subset _ _) (fun _ h ↦ h.1)
  have h := (measureReal_mono hs (measure_ne_top_of_subset hu hf.ne)).trans
    (measureReal_union_le _ _)
  have ht' : volume.real (outside f L) ≤ C * L ^ e :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  linarith

variable {ι : Type*} [Fintype ι] {m B : ℕ} {A : BranchData ι m B}

/-- Formation of the capped region from the dehomogenized branch forms.
The exponent used in the parameter comparison is uniform in the largest
multiplicity. -/
theorem has_region (hh : Homogeneous f B) (hc₀ : Continuous f) (hn : ∃ z, f z ≠ 0)
    (hl : OrderBound (fun t ↦ f (1,t)) A.maxIndex)
    (hr : OrderBound (fun t ↦ f (t,1)) A.maxIndex) :
    ∃ G : Region (2 * (m:ℝ) / B), G.V = volume.real (region f) ∧
      ∀ y, G.cap y = volume.real (clip f (Real.sqrt y)) := by
  obtain ⟨hv, hf, c, hc, h⟩ := real_factor A.maxIndex_bounds.1 A.maxIndex_bounds.2 hh hc₀ hn hl hr
  have ha := A.maxIndex_bounds.1
  have ham : A.maxIndex ≤ m := by
    unfold BranchData.maxIndex
    exact Finset.sup_le_iff.mpr fun i _ ↦ (A.cycle i).index_lt.le
  have hV : 0 < volume.real (region f) := ENNReal.toReal_pos hv.ne' hf.ne
  let V := volume.real (region f)
  refine ⟨Region.of_volume (a := (A.maxIndex : ℝ)) (C := max V c)
    (by exact_mod_cast ha) (by exact_mod_cast ham) (by exact_mod_cast A.hyperbolic)
    hV (le_max_left _ _) (fun L ↦ volume.real (clip f L)) ?_ ?_, rfl, fun _ ↦ rfl⟩
  · intro L hl
    exact ⟨measureReal_nonneg, measureReal_mono (clip_subset _ _) hf.ne, clip_box _ hl⟩
  · intro L hl
    have hL := zero_lt_one.trans_le hl
    exact (clip_tail hf hc hL (h L hL)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem scale (h : Homogeneous f B) (L : ℝ) {r : ℝ} (hr : 0 < r) :
    volume.real (domain f L (r ^ B)) = r^2 * volume.real (clip f (L/r)) := by
  have hp := pow_pos hr B
  have he : clip f (L/r) = (r • ·) ⁻¹' domain f L (r ^ B) := by
    ext x
    change ((0 < |f x| ∧ |f x| ≤ 1) ∧ max |x.1| |x.2| ≤ L/r) ↔
      ((0 < |f (r*x.1,r*x.2)| ∧ |f (r*x.1,r*x.2)| ≤ r ^ B) ∧
        max |r*x.1| |r*x.2| ≤ L)
    rw [h, Prod.mk.eta, abs_mul, abs_of_pos hp, abs_mul, abs_mul, abs_of_pos hr,
      ← mul_max_of_nonneg _ _ hr.le, le_div_iff₀' hr, mul_pos_iff_of_pos_left hp,
      mul_le_iff_le_one_right hp]
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [he, measureReal_def, measureReal_def,
    Measure.addHaar_preimage_smul (volume : Measure (ℝ × ℝ)) hr.ne',
    hdim, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    abs_of_pos (by positivity), mul_inv_cancel_left₀ (by positivity)]

end Volume

end BeyondBox.FieldParameters
