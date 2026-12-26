module

public import BeyondBox.Joint.Finite
public import BeyondBox.Joint.Metric

/-!
# The joint determinant inequality

The numerical contributions are the absolute height convention for the
determinant line. One may take product weights over the finitely many
geometric lifts, archimedean places and places over the counting prime.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Classical

namespace BeyondBox.Joint

variable {D W : Type*} [Fintype D] [Fintype W] {h : Widths D} {p : ℕ} [Fact p.Prime]
  {a : (D → ℤ) →+ (W → ZMod p)} {t z C : ℝ}

structure Frames (h : Widths D) (a : (D → ℤ) →+ (W → ZMod p)) (t z C : ℝ) where
  U : Submodule ℝ (Space D)
  [full : IsZLattice ℝ (h.lattice U)]
  count : ℕ
  w : Fin count → ℝ
  positive : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  arch : Fin count → AtInfinity h U W
  finite : Fin count → AtPrime (h.direction U a) t
  evaluate : z ≤ C + ∑ i, w i *
    (Real.log ((finite i).norm (finite i).M.det) - Real.log (arch i).size)

attribute [instance] Frames.full

theorem Frames.local_le (Y : Frames h a t z C) (ht : 0 ≤ t) (i : Fin Y.count) :
    Real.log ((Y.finite i).norm (Y.finite i).M.det) - Real.log (Y.arch i).size ≤
      Real.log (h.score Y.U a t) := by
  have h₀ := ZLattice.covolume_pos (h.lattice Y.U) volume
  have hv := Real.log_le_log h₀ (Y.arch i).bound
  rw [Widths.score,one_div,Real.log_inv,
    Real.log_mul (Lattice.charge_pos _ _).ne' h₀.ne']
  linarith only [hv,(Y.finite i).bound ht]

theorem Frames.determinant (Y : Frames h a t z C) (ht : 0 ≤ t) :
    z ≤ C + Real.log (h.score Y.U a t) := by
  have h₁ := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (Y.local_le ht i) (Y.positive i))
  rw [← sum_mul,Y.total,one_mul] at h₁
  exact Y.evaluate.trans (add_le_add_right h₁ C)

theorem Frames.bounded (Y : Frames h a t z C) (ht : 0 ≤ t) {B : ℝ}
    (hb : ∀ U, IsZLattice ℝ (h.lattice U) → h.score U a t ≤ B) :
    z ≤ C + Real.log B :=
  (Y.determinant ht).trans (add_le_add_right
    (Real.log_le_log (h.score_pos Y.U a t) (hb Y.U Y.full)) _)

end BeyondBox.Joint
