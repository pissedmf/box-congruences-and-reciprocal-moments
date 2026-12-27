module

public import BeyondBox.GranvilleCount.RealForm
public import BeyondBox.TwistParameters.Slack

/-!
# Clipped areas for either sign convention
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RankSlack

open BeyondBox.GranvilleCount BeyondBox.TwistParameters

open MeasureTheory Set
open scoped ENNReal

def chosen (F : ℝ × ℝ → ℝ) (positive : Bool) : Set (ℝ × ℝ) :=
  {z | 0 < |F z| ∧ |F z| ≤ 1 ∧ (positive = true → 0 < F z)}

def full (F : ℝ × ℝ → ℝ) (positive : Bool) :=
  volume.real (chosen F positive)

def clip (F : ℝ × ℝ → ℝ) (positive : Bool) (B : ℝ) :=
  volume.real (chosen F positive ∩ squareBox B)

variable {F : ℝ × ℝ → ℝ} {n : ℕ} {positive : Bool}

private lemma chosen_subset : chosen F positive ⊆ body F :=
  fun _ h => ⟨h.1,h.2.1⟩

theorem full_pos (h : RegularForm F n) (hn : 6 ≤ n)
    (hw : positive = true → ∃ z, 0 < F z) : 0 < full F positive := by
  have h' : RegularForm F (n-2+2) := by rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)]
  cases positive with
  | false =>
    have he : chosen F false = body F := by ext; simp [chosen,body]
    rw [full,he]
    exact h'.positive (by omega)
  | true =>
    obtain ⟨z,hz⟩ := hw rfl
    let r := (1 + F z)⁻¹
    have hr : 0 < r := by unfold r; positivity
    have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right hz.le)
    have hu : F (r • z) < 1 := by
      rw [h.homogeneous]
      refine (mul_le_mul_of_nonneg_right (pow_le_of_le_one hr.le hr' (by omega)) hz.le).trans_lt ?_
      rw [show r = (1+F z)⁻¹ from rfl, inv_mul_lt_iff₀ (by positivity)]
      linarith
    let U := {x | 0 < F x ∧ F x < 1}
    have ho : IsOpen U := (isOpen_lt continuous_const h.continuous).inter
      (isOpen_lt h.continuous continuous_const)
    have he : U.Nonempty := ⟨r • z, by rw [h.homogeneous]; positivity, hu⟩
    have hs : U ⊆ chosen F true := by
      intro x hx
      exact ⟨abs_pos.mpr hx.1.ne',(abs_of_pos hx.1).trans_le hx.2.le,fun _ => hx.1⟩
    refine ENNReal.toReal_pos ((ho.measure_pos volume he).trans_le (measure_mono hs)).ne' ?_
    exact ne_top_of_le_ne_top (h'.finite (by omega)) (measure_mono chosen_subset)

structure Control (F : ℝ × ℝ → ℝ) (n : ℕ) (positive : Bool) (C : ℝ) : Prop where
  pos : 0 < C
  full_le : full F positive ≤ C
  clip_le : ∀ B : ℝ, 0 < B → |clip F positive B| ≤ C
  loss : ∀ r : ℝ, 0 < r →
    |clip F positive r⁻¹ - full F positive| ≤ C * min 1 (r^(n-2))

theorem control (h : RegularForm F n) (hn : 6 ≤ n) (positive : Bool) :
    ∃ C : ℝ, Control F n positive C := by
  have h' : RegularForm F (n-2+2) := by rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)]
  obtain ⟨C,hc,hC⟩ := h'.tail (by omega)
  let D := max C (full F positive)
  have hp : 0 < D := hc.trans_le (le_max_left _ _)
  have hf : volume (chosen F positive) ≠ ∞ :=
    ne_top_of_le_ne_top (h'.finite (by omega)) (measure_mono chosen_subset)
  have ha (B : ℝ) : clip F positive B ≤ full F positive :=
    measureReal_mono inter_subset_left hf
  refine ⟨D,hp,le_max_right _ _,?_,?_⟩
  · intro B _
    rw [abs_of_nonneg (show 0 ≤ clip F positive B from measureReal_nonneg)]
    exact (ha B).trans (le_max_right _ _)
  · intro r hr
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (ha _)),
      mul_min_of_nonneg _ _ hp.le,mul_one]
    refine le_min ((sub_le_self _ (show 0 ≤ clip F positive r⁻¹ from
      measureReal_nonneg)).trans (le_max_right _ _)) ?_
    have he := measureReal_inter_add_sdiff (μ := volume) (s := chosen F positive)
      (show MeasurableSet (squareBox r⁻¹) from measurableSet_Icc.prod measurableSet_Icc) hf
    rw [clip,full,← eq_sub_of_add_eq' he]
    have ht := (measure_mono
      (sdiff_subset_sdiff_left (t := squareBox r⁻¹) (chosen_subset (positive := positive)))).trans (hC r⁻¹ (by positivity))
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    rw [ENNReal.toReal_ofReal (by positivity),inv_pow,div_inv_eq_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end BeyondBox.RankSlack
