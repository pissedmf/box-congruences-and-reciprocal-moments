module

public import BeyondBox.DigitPath.Base
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exact geometry of a continued-fraction cylinder
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


open MeasureTheory

def chart (p : Frame) (x : ℝ) := (p.num + x * p.old) / (p.den + x * p.last)

def cell (p : Frame) := chart p '' Set.Ioo 0 1

def closedCell (p : Frame) := chart p '' Set.Icc 0 1

def width (p : Frame) : ℝ := 1 / (p.den * ((p.den:ℝ)+p.last))

variable {p : Frame} {x y : ℝ} {j : ℕ}

theorem chart_zero (p : Frame) : chart p 0 = (frac p : ℝ) := by
  simp [chart,frac,Rat.divInt_eq_div]

namespace Sound

theorem den_pos (h : Sound p) : 0 < (p.den : ℝ) := by exact_mod_cast h.pos

theorem bottom (h : Sound p) (hx : 0 ≤ x) : 0 < p.den + x * p.last :=
  add_pos_of_pos_of_nonneg h.den_pos (by positivity)

theorem reduced (h : Sound p) : (frac p).num = p.num ∧ (frac p).den = p.den := by
  let r := Rat.mk' p.num p.den h.pos.ne' (by
    have hh := Int.isCoprime_iff_gcd_eq_one.mp (Frame.reduced h.det)
    change p.num.natAbs.gcd ((p.den:ℤ).natAbs) = 1 at hh
    rw [Int.natAbs_natCast] at hh
    exact hh)
  rw [show frac p = r from Rat.num_divInt_den r]
  exact ⟨rfl,rfl⟩

theorem continuous (h : Sound p) : ContinuousOn (chart p) (Set.Icc 0 1) := by
  unfold chart
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ hx => (h.bottom hx.1).ne')

theorem diff (h : Sound p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    chart p y - chart p x = (p.det:ℝ) * (y-x) /
      ((p.den + y * p.last) * (p.den + x * p.last)) := by
  have hp := h.bottom hx
  have hq := h.bottom hy
  unfold chart Frame.det
  push_cast
  rw [div_sub_div _ _ hq.ne' hp.ne']
  congr 1
  ring

theorem mono (h : Sound p) :
    StrictMonoOn (chart p) (Set.Icc 0 1) ∨ StrictAntiOn (chart p) (Set.Icc 0 1) := by
  have hd : |(p.det:ℝ)| = 1 := by exact_mod_cast h.det
  rcases le_total 0 (p.det:ℝ) with ht|ht
  · rw [abs_of_nonneg ht] at hd
    left
    intro x hx y hy hxy
    rw [← sub_pos,h.diff hx.1 hy.1,hd]
    exact div_pos (mul_pos one_pos (sub_pos.mpr hxy)) (mul_pos (h.bottom hy.1) (h.bottom hx.1))
  rw [abs_of_nonpos ht] at hd
  right
  intro x hx y hy hxy
  rw [← sub_neg,h.diff hx.1 hy.1]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith)
    (sub_pos.mpr hxy)) (mul_pos (h.bottom hy.1) (h.bottom hx.1))

theorem injective (h : Sound p) : Set.InjOn (chart p) (Set.Icc 0 1) := by
  rcases h.mono with hh|hh
  · exact hh.injOn
  exact hh.injOn

theorem closed_compact (h : Sound p) : IsCompact (closedCell p) :=
  isCompact_Icc.image_of_continuousOn h.continuous

theorem measurable (h : Sound p) : MeasurableSet (cell p) := by
  unfold cell
  rcases h.mono with hh|hh
  · rw [ContinuousOn.image_Ioo_of_strictMonoOn zero_le_one h.continuous hh]
    exact measurableSet_Ioo
  rw [ContinuousOn.image_Ioo_of_strictAntiOn zero_le_one h.continuous hh]
  exact measurableSet_Ioo

theorem finite (h : Sound p) : volume (cell p) ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt (measure_mono (Set.image_mono Set.Ioo_subset_Icc_self))
    h.closed_compact.measure_lt_top)

theorem volume_cell (h : Sound p) : volume.real (cell p) = width p := by
  have he : |chart p 1 - chart p 0| = width p := by
    have hd : |(p.det:ℝ)| = 1 := by exact_mod_cast h.det
    rw [h.diff le_rfl zero_le_one,abs_div,abs_of_pos (mul_pos (h.bottom zero_le_one)
      (h.bottom (x:=0) le_rfl)),abs_mul,hd]
    simp [width,mul_comm]
  rw [← he,cell]
  rcases h.mono with hh|hh
  · have hv := hh (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_lt_one
    rw [ContinuousOn.image_Ioo_of_strictMonoOn zero_le_one h.continuous hh,
      Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hv.le),abs_of_pos (sub_pos.mpr hv)]
  have hv := hh (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_lt_one
  rw [ContinuousOn.image_Ioo_of_strictAntiOn zero_le_one h.continuous hh,
    Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hv.le),abs_sub_comm,
    abs_of_pos (sub_pos.mpr hv)]

theorem distance (h : Sound p) (hx : x ∈ closedCell p) (hy : y ∈ closedCell p) :
    |x-y| ≤ 1 / (p.den:ℝ)^2 := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  have hd : |(p.det:ℝ)| = 1 := by exact_mod_cast h.det
  rw [h.diff hv.1 hu.1,abs_div,abs_mul,hd,one_mul,abs_of_pos (mul_pos (h.bottom hu.1)
    (h.bottom hv.1)),sq]
  refine div_le_div₀ zero_le_one (abs_le.mpr ⟨?_,?_⟩) (mul_pos h.den_pos h.den_pos)
    (mul_le_mul (le_add_of_nonneg_right (mul_nonneg hu.1 (Nat.cast_nonneg _)))
      (le_add_of_nonneg_right (mul_nonneg hv.1 (Nat.cast_nonneg _))) h.den_pos.le
      (h.bottom hu.1).le)
  · linarith [hu.1,hv.2]
  linarith [hu.2,hv.1]

end Sound

end BeyondBox.DigitPath
