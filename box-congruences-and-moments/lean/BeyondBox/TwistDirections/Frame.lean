module

public import BeyondBox.TwistDirections.Tail
public import BeyondBox.TwistDirections.Prune

/-!
# Directional counting data and a quantitative finite-window error estimate
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped Topology ENNReal

variable {n : ℕ} {P V W : Type*} {J : Finset (Fin n)} {T : Profiles n P}
  {α η X C E z A M : ℝ} {long : Bool} {h q : V → ℝ} {Q : ℝ × ℝ → ℝ}

/-- One scale of the physical count, with per-root and per-vector data.
No aggregate count or asymptotic estimate is included. -/
structure Frame (T : Profiles n P) (J : Finset (Fin n)) (W : Type*) (h q : V → ℝ)
    (Q : ℝ × ℝ → ℝ) (long : Bool) (α η X C E z A M : ℝ) where
  census : Census T V J α η X C E
  rows : Rows census W (volume.real (realWindow Q η)) z ⌊X^(truncExp long η)⌋₊
  lam : Entry P W → ℝ
  torsion : |2*A - census.vectorCount| ≤ E
  lifts : rows.Lifts M
  lower : ∀ y ∈ rows.retained, 1 ≤ lam y
  discrepancy : ∀ y ∈ rows.retained, rows.err y ≤ M * (1 + T.dilation X y.1 / lam y)
  short : long = false → rows.ShortData M
  height : long = true → rows.LongData M h q
  minima : long = true → Minima (rows.ordinary lam) h q lam X M

namespace Frame

variable (F : Frame T J W h q Q long α η X C E z A M)

theorem density_saving (D : Margins long α η X M) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hv : volume.real (realWindow Q η) ≤ M) (hZ : zetaThreeHalves ≤ M) (hη : η < 1) :
    Real.sqrt X * volume.real (realWindow Q η) * F.rows.densLoss ≤
      (Real.sqrt X / M) * majorMass T J α η X := by
  have hm := D.mpos
  have hb : 0 ≤ majorMass T J α η X := majorMass_nonneg
  have hn : 0 ≤ F.rows.densLoss :=
    sum_nonneg fun p hp => tsum_nonneg fun k => by
      split
      · exact (F.rows.density p hp).nonneg _
      · exact le_rfl
  have hk := D.trunc.trans_lt (Nat.lt_floor_add_one _)
  have he := F.lifts.density_bound hz D.budget hη hk
  have he' : M^5 * F.rows.densLoss ≤ M^3 * majorMass T J α η X := by
    refine he.trans ?_
    have h2 : M^2 ≤ M^3 := pow_le_pow_right₀ D.budget (by decide)
    linarith [mul_le_mul_of_nonneg_right h2 hb,
      mul_le_mul_of_nonneg_left hZ (mul_nonneg hm.le hb)]
  have hs : M * volume.real (realWindow Q η) * F.rows.densLoss ≤ majorMass T J α η X := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < M^3)
    linarith [mul_le_mul_of_nonneg_left hv
      (by positivity : 0 ≤ M^4 * F.rows.densLoss)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg X)]

theorem arithmetic (D : Margins long α η X M) (he : M = X^(lossExp η))
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hη : 0 < η) (hη' : η < 1) (hα : α ≤ 1/8)
    (hv : volume.real (realWindow Q η) ≤ M) (hZ : zetaThreeHalves ≤ M)
    (hr : (η⁻¹)^2 ≤ M) (hb : long = true → BoxControl h q (X^2) M) :
    |F.census.coreCount - Real.sqrt X * volume.real (realWindow Q η) *
        T.prefactor J (4*α) η X| ≤ (Real.sqrt X / M) * (8 + 3*majorMass T J α η X) := by
  have hl : F.rows.Bounds F.lam M := by
    refine ⟨fun p hp k hk => ?_, F.lower, F.discrepancy⟩
    subst M
    exact F.lifts.retained hη D.index_le hp hk
  refine (F.rows.on_window measureReal_nonneg).trans ?_
  have hs := F.density_saving D hz hv hZ hη'
  cases long with
  | false =>
    have ht := (F.short rfl).bound D
    have hu := hl.short D rfl hη
    have hm := D.mpos
    linarith [show 0 ≤ Real.sqrt X / M by positivity]
  | true =>
    have ht := (F.height rfl).bound D hα hη hr (hb rfl)
    have hu := hl.long_range D rfl hη (D.inverse (F.minima rfl) (hb rfl))
    linarith

include F in
theorem comparison (D : Margins long α η X M) (he : M = X^(lossExp η))
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hη : 0 < η) (hη' : η < 1) (hα : α ≤ 1/8)
    (hc : 0 < C) (hE : E ≤ M)
    (hv : volume.real (realWindow Q η) ≤ M) (hZ : zetaThreeHalves ≤ M)
    (hr : (η⁻¹)^2 ≤ M) (hb : long = true → BoxControl h q (X^2) M)
    (hw : Census.heightWindow T J α η X E) (hf : Census.beyondFace T J α η X C) :
    |2*A - Real.sqrt X * volume.real (realWindow Q η) * T.prefactor J (4*α) η X| ≤
      (Real.sqrt X / M) * (9 + 3*majorMass T J α η X) +
      archCost C * Real.sqrt X * T.boundary J (4*α) η X := by
  have ht := F.torsion.trans (hE.trans (show M ≤ Real.sqrt X / M by
    simpa using D.unit (by decide : 1 < 20)))
  have hu := F.census.boundary_bound hc hη hη' D.xpos hw hf
  have hs := F.arithmetic D he hz hη hη' hα hv hZ hr hb
  rw [abs_le] at ht hu hs ⊢
  constructor <;> linarith

end Frame

end BeyondBox.TwistDirections
