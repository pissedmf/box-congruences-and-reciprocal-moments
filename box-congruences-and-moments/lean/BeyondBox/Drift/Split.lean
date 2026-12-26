module

public import BeyondBox.Drift.Unique

/-!
# A thin band above a short initial segment of rows
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Arc Endpoint Hyperbola
open Size hiding row
open scoped Topology

namespace Drift

variable {a h k : ℤ} {q d i j m n u v J : ℕ}
  {A B C L T X Y Z t z x y : ℝ}

structure Split (T L z : ℝ) : Prop where
  top : 0 < T
  width : 0 < L
  pos : 0 < z
  choice : 1 ≤ z ∨ L ≤ T*z^2

def height (T X Y : ℝ) (u v : ℕ) := T*(u/X)*(v/Y)

def band (T X Y t L : ℝ) (u v : ℕ) := height T X Y u v ∈ Set.Icc t (t+2*L)

theorem flip (T X Y t L : ℝ) (u v : ℕ) :
    band T X Y t L u v ↔ band T Y X t L v u := by
  unfold band height
  rw [mul_right_comm]

theorem Split.slim (h : Split T L z) (hx : 0 < X) (hu : (u:ℝ) ≤ X) (hz : X*z < u) :
    L ≤ T*(u/X)*z := by
  have hi := h.top
  have hj := h.pos
  rcases h.choice with ha|ha
  · exact False.elim (hz.not_ge (hu.trans (le_mul_of_one_le_right hx.le ha)))
  rw [sq] at ha
  rw [mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((lt_div_iff₀ hx).mpr (by rwa [mul_comm])).le hj.le) hi.le)

theorem Split.diameter (h : Split T L z) (hx : 0 < X) (hy : 0 < Y)
    (hu : (u:ℝ) ≤ X) (hz : X*z < u)
    (hv : band T X Y t L u v) (hw : band T X Y t L u j) :
    (j:ℝ)-v ≤ 2*Y*z := by
  have ht := h.top
  have hi := (mul_pos hx h.pos).trans hz
  have hf : height T X Y u j - height T X Y u v ≤ 2*L := by
    linarith [hw.2,hv.1]
  apply le_of_mul_le_mul_left _ (show 0 < T*(u/X)/Y by positivity)
  unfold height at hf
  have hh := h.slim hx hu hz
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,show T*(u/X)*(2*Y*z)/Y = 2*(T*(u/X)*z)
    by field_simp]
  rw [mul_sub,sub_div,mul_div_assoc _ (j:ℝ),mul_div_assoc _ (v:ℝ)]
  linarith only [hf,hh]

theorem on_segment (hx : 0 ≤ X) (hu : u ∈ segmentN ⌊X⌋₊) :
    (0:ℝ)<u ∧ (u:ℝ) ≤ X := by
  rwa [← mem_strip le_rfl hx,strip_zero]

end Drift

end BeyondBox.Pairs
