module

public import BeyondBox.SelbergArc.Harmonics

/-!
# Finite Parseval identity for real single-sided Fourier expansions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SelbergArc

open Pairs Pairs.Size Pairs.Variance MeasureTheory
open scoped ComplexConjugate

def series (M : ℕ) (z : ℕ → ℂ) (y : ℝ) :=
  ∑ h ∈ segmentN M, tone (-h) (z h) y

theorem good_series (M : ℕ) (z : ℕ → ℂ) : Good (series M z) :=
  good_sum (F := fun h : ℕ => tone (-h) (z h)) (fun _ _ => good_tone ..)

theorem avg_series (M : ℕ) (z : ℕ → ℂ) : avg (series M z) = 0 := by
  unfold series
  rw [avg_sum (F := fun h : ℕ => tone (-h) (z h)) (fun _ _ => good_tone ..)]
  refine sum_eq_zero fun h hh => ?_
  have hh' := (seg.mp hh).1
  exact avg_tone (by exact neg_ne_zero.mpr (by positivity)) (by simp [e_neg]) _

theorem avg_series_sq (M : ℕ) (z : ℕ → ℂ) :
    avg (fun y => (series M z y)^2) = (1/2) * ∑ h ∈ segmentN M, ‖z h‖^2 := by
  simp_rw [series, sq (∑ _h ∈ segmentN M, _), sum_mul_sum]
  rw [avg_sum (F := fun h : ℕ => fun y => ∑ k ∈ segmentN M,
    tone (-h) (z h) y * tone (-k) (z k) y) (fun h _ =>
      good_sum (F := fun k : ℕ => fun y => tone (-h) (z h) y * tone (-k) (z k) y)
        (fun _ _ => (good_tone ..).mul (good_tone ..))), mul_sum]
  refine sum_congr rfl fun h hh => ?_
  rw [avg_sum (F := fun k : ℕ => fun y => tone (-h) (z h) y * tone (-k) (z k) y)
    (fun _ _ => (good_tone ..).mul (good_tone ..)),
    sum_congr rfl (fun k hk => avg_tone_product (seg.mp hh).1 (seg.mp hk).1 (z h) (z k)),
    sum_ite_eq, ite_eq_left hh, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- A constant and a finite series, indexed by the positive frequencies. -/
def poly (M : ℕ) (c : ℝ) (z : ℕ → ℂ) (y : ℝ) := c + series M z y

theorem good_poly (M : ℕ) (c : ℝ) (z : ℕ → ℂ) : Good (poly M c z) :=
  good_add (good_const _) (good_series ..)

theorem abs_poly_le (M : ℕ) (c : ℝ) (z : ℕ → ℂ) (y : ℝ) :
    |poly M c z y| ≤ |c| + ∑ h ∈ segmentN M, ‖z h‖ := by
  exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun h _ => abs_tone_le _ _ _)))

theorem avg_poly_sq (M : ℕ) (c : ℝ) (z : ℕ → ℂ) :
    avg (fun y => (poly M c z y)^2) = c^2 + (1/2) * ∑ h ∈ segmentN M, ‖z h‖^2 := by
  have he (y : ℝ) : (poly M c z y)^2 = c^2 + (2*c*series M z y + (series M z y)^2) := by
    rw [poly]
    ring
  have hs := good_series M z
  simp_rw [he]
  rw [avg_add (good_const _) (good_add ((good_const _).mul hs) hs.sq),
    avg_const, avg_add ((good_const _).mul hs) hs.sq, avg_mul, avg_series, mul_zero, zero_add,
    avg_series_sq]

end BeyondBox.SelbergArc
