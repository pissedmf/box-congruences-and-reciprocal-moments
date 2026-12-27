module

public import BeyondBox.TwistKummer.Support
public import BeyondBox.TwistKummer.Duplication
public import BeyondBox.TwistKummer.Metric
public import BeyondBox.RadicalBound.Heights
public import Mathlib.Tactic.FinCases

/-!
# A projective height bound on a dominating pair stratum
-/

@[expose] public section

noncomputable section

open Finset Filter Real Height BoxMoments.Geometry BoxMoments.Sections BeyondBox.RadicalBound
open scoped Classical

namespace BeyondBox.TwistKummer.PairModel


variable {A B : ℤ} {Y : FixedPair}

def offset (A B : ℤ) : ℝ :=
  2 * totalWeight ℚ * log 2 + logHeight₁ (A:ℚ) + logHeight₁ (B:ℚ)

theorem shift_bound (x : ℚ) :
    logHeight₁ (cubic A B x) ≤ 4 * logHeight₁ x + offset A B := by
  have hp := logHeight₁_pow x 3
  norm_num only [Nat.cast_ofNat] at hp
  unfold cubic offset
  linarith only [hp, logHeight₁_mul_le (A:ℚ) x, logHeight₁_add_le (x^3) ((A:ℚ)*x),
    logHeight₁_add_le (x^3 + (A:ℚ)*x) (B:ℚ)]

theorem log_naive (x : ℚ) : logHeight₁ x = log (naive x) := by
  rw [logHeight₁_eq_logHeight]
  exact Duplication.log_naive x

theorem coordinate_sum (P : Kummer (cubic A B)) :
    logHeight₁ P.u + logHeight₁ P.v + logHeight₁ P.z ≤
    6 * projectHeight P + offset A B := by
  have hu : logHeight₁ P.u ≤ projectHeight P := by
    rw [log_naive]
    exact le_max_left _ _
  have hv : logHeight₁ P.v ≤ projectHeight P := by
    rw [log_naive]
    exact le_max_right _ _
  have hs := logHeight₁_mul_le (cubic A B P.u) (cubic A B P.v)
  rw [← P.equation, logHeight₁_pow, Nat.cast_ofNat] at hs
  linarith only [hu,hv,hs,shift_bound (A := A) (B := B) P.u,
    shift_bound (A := A) (B := B) P.v]

def coordinates (P Q : Kummer (cubic A B)) : Fin 6 → ℚ :=
  ![P.u, P.v, P.z, Q.u, Q.v, Q.z]

theorem coordinates_bound (P Q : Kummer (cubic A B)) :
    inputHeight (coordinates P Q) ≤
    6 * (projectHeight P + projectHeight Q) + 2 * offset A B := by
  simp [inputHeight, coordinates, Fin.sum_univ_succ]
  linarith only [coordinate_sum P, coordinate_sum Q]

open MvPolynomial

/-- A rational inverse, after clearing the denominators of its
homogeneous coordinates. No affine-space parametrization of the stratum
is needed. The remaining logarithmic metric ratio is on a compact set. -/
structure Inverse (Y : FixedPair) (left right : PointsOf Y → Kummer (cubic A B)) where
  dim : ℕ
  poly : Fin (dim+1) → MvPolynomial (Fin 6) ℚ
  domain : Set (PointsOf Y)
  generic : domain ∈ Y.datum.generic
  metric : Ratio (fun y : domain ↦
    Y.hA y.val - logHeight (fun i ↦ eval (coordinates (left y.val) (right y.val)) (poly i)))

theorem Inverse.bound {left right : PointsOf Y → Kummer (cubic A B)} (D : Inverse Y left right) :
    ∃ m b : ℝ, 0 < m ∧ ∀ᶠ y in Y.datum.generic,
      Y.hA y ≤ m * (projectHeight (left y) + projectHeight (right y)) + b := by
  choose n c hn hc using fun i ↦ polynomial_height (D.poly i)
  obtain ⟨T, _, ht⟩ := D.metric.bounded
  let L := (∑ i, n i) + 1
  have hl : 0 < L := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ ↦ hn i) one_pos
  refine ⟨6 * L, L * (2 * offset A B) + ∑ i, c i + T, by positivity, ?_⟩
  filter_upwards [D.generic] with y hy
  let z := coordinates (left y) (right y)
  have hp := projective_le_sum (fun i ↦ eval z (D.poly i))
  have hs := sum_le_sum (s := univ) (fun i _ ↦ hc i z)
  rw [sum_add_distrib, ← sum_mul] at hs
  have hu := mul_le_mul_of_nonneg_left (coordinates_bound (left y) (right y)) hl.le
  have hm := (abs_le.mp (ht ⟨y,hy⟩)).2
  change Y.hA y - logHeight (fun i ↦ eval z (D.poly i)) ≤ T at hm
  have hi : (∑ i, n i) * inputHeight z ≤ L * inputHeight z :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (inputHeight_nonneg z)
  refine (sub_le_iff_le_add'.mp hm).trans ((add_le_add (hp.trans
    (hs.trans (add_le_add (hi.trans hu) le_rfl))) le_rfl).trans_eq ?_)
  ring

end BeyondBox.TwistKummer.PairModel
