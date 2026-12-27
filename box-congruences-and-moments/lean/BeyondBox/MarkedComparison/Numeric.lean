module

public import BeyondBox.MarkedComparison.Success
public import Mathlib.Tactic.GCongr
public import BeyondBox.MarkedComparison.Factorial
public import BeyondBox.MarkedComparison.BandReciprocal

/-!
# Uniform numerical conditions for the marked comparison
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

/-- A common elementary growth parameter J at least 1 bounds the number
of tags, cells, powers of the harmonic sum and other non-saving factors. -/
theorem first_budget {F L P E X H B M J : ℝ}
    (hF : 0 ≤ F) (hF' : F ≤ J) (hL : 0 ≤ L) (hL' : L ≤ J)
    (hP : 0 < P) (hE : E ≤ X/P^2) (hX : 0 ≤ X)
    (hH : H ≤ J) (hB : 0 ≤ B) (hB' : B ≤ J)
    (hM : 0 ≤ M) (hM' : M ≤ J) (hJ : 1 ≤ J) :
    F * (4 * L * (P * E + X * H * B * M / P)) ≤ 8 * X * J ^ 5 / P := by
  have hJ₀ : 0 ≤ J := by linarith
  have h₁ : P * E ≤ X * J^3 / P := by
    calc
      _ ≤ P * (X/P^2) := mul_le_mul_of_nonneg_left hE hP.le
      _ = X * 1 / P := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_le_pow₀ hJ) hX) hP.le
  have h₂ : X * H * B * M / P ≤ X * J^3 / P := by
    rw [show X * J^3 = X * J * J * J by ring]
    apply div_le_div_of_nonneg_right _ hP.le
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hH hX) hB' hB (by positivity))
      hM' hM (by positivity)
  calc
    _ ≤ J * (4 * J * (X * J^3 / P + X * J^3 / P)) := by
      have hi := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
        (show 0 ≤ 4 * L by positivity)
      refine (mul_le_mul_of_nonneg_left hi hF).trans ?_
      exact mul_le_mul hF' (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL' (by norm_num)) (by positivity)) (by positivity) hJ₀
    _ = _ := by ring

theorem second_budget {R X H F C B T δ M P J : ℝ}
    (hR : 0 ≤ R) (hR' : R ≤ J) (hX : 0 ≤ X) (hH : 0 ≤ H) (hH' : H ≤ J)
    (hF : 0 ≤ F) (hF' : F ≤ J) (hC : 0 ≤ C) (hC' : C ≤ J)
    (hB : B ≤ 1/P) (hT : T ≤ 1/P) (hδ : δ ≤ 1/P)
    (hM : 0 ≤ M) (hM' : M ≤ J) (hP : 0 < P) :
    R * (X * H * F * (C * (B + T + 2 * δ)) * M) ≤ 4 * X * J^5 / P := by
  have hJ := hF.trans hF'
  have h₁ : C * (B + T + 2 * δ) ≤ J * (4 / P) := by
    exact (mul_le_mul_of_nonneg_left
      (show B + T + 2 * δ ≤ 4 / P by rw [show (4:ℝ) / P = 4 * (1/P) by ring]; linarith) hC).trans
        (mul_le_mul_of_nonneg_right hC' (by positivity))
  calc
    _ ≤ J * (X * J * J * (J * (4/P)) * J) := by
      have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ X * H * F by positivity)
      have h₃ := mul_le_mul_of_nonneg_right h₂ hM
      refine (mul_le_mul_of_nonneg_left h₃ hR).trans ?_
      gcongr
    _ = _ := by ring

/-- The repeat threshold is independent of the sieve cutoff. -/
theorem repeat_budget {P X H B J w : ℝ} (hP : 0 < P) (hX : 0 ≤ X)
    (hH : H ≤ J) (hB : 0 ≤ B) (hB' : B ≤ J)
    (hJ : 1 ≤ J) (hw : P ^ 2 ≤ w) :
    (P * (X * (2 * w⁻¹)) + X * H / P) * B ≤ 3 * X * J ^ 2 / P := by
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hJ' : 0 < J := by linarith
  have h₁ : P * (X * (2 * w⁻¹)) ≤ 2 * X * J / P := by
    calc
      _ ≤ P * (X * (2 * (P^2)⁻¹)) := by gcongr
      _ = 2 * X * 1 / P := by field_simp
      _ ≤ _ := by gcongr
  have h₂ : X * H / P ≤ X * J / P := by gcongr
  exact (mul_le_mul (add_le_add h₁ h₂) hB' hB (by positivity)).trans_eq (by ring)

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

open Real

variable {ι κ ζ γ : Type*} [Fintype ι] [Fintype κ]

structure Scale (X w : ℕ) (s : ℤ) (t : ℕ) (P J : ℝ) : Prop where
  hJ : 1 ≤ J
  hP : 0 < P
  log : 1 + Real.log X ≤ J
  linear : (1 + Real.log X) ^ t ≤ J
  quadratic : (1 + Real.log X) ^ (t ^ 2) ≤ J
  amplitude_le : amplitude w X s ≤ J
  cramer_le : cramer (small w) ≤ J
  tail : displacement w (X*s.natAbs) ≤ 1/P

namespace Chart

variable {T : Chart ι κ ζ γ} {X w : ℕ} {s : ℤ} {P J : ℝ}

/-- Conditions on choices and input precision for one chart. In particular
the band contribution is estimated by injectivity into [1,X]. -/
structure Bounds (I : T.Inputs s X w) (P J : ℝ) : Prop where
  hA : I.trunc = P
  cells : I.cells ≤ J
  period : 1 + log (MarkedComparison.period (Fintype.card (Option ι)) X) ≤ J
  hughes : ∑ x ∈ I.shifts, I.err x ≤ X / P^2
  pieces : (I.subdivision.pieces.card : ℝ) ≤ J
  bv : I.bvUnit ≤ 1/P
  factorial : cramer (small w) ^ 4 / 2^I.order ≤ 1/P
  rest : ∀ p ∈ MarkedComparison.rest T.P, ∏ i, p i ≤ X

theorem Bounds.cost_le {I : T.Inputs s X w} (h : Bounds I P J)
    (hp : Separated T.P) (H : Scale X w s (Fintype.card κ) P J) :
    I.cost ≤ 12 * X * J^5 / P := by
  have h₁ := (hp.reciprocal_le I.hX).trans H.log
  have h₂ := ((Separated.restrict_some hp).reciprocal_le h.rest).trans H.log
  have n₁ : 0 ≤ reciprocal T.P := prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have n₂ : 0 ≤ ∏ i, ∑ q ∈ T.P (some i), (q:ℝ)⁻¹ :=
    prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hL : 0 ≤ 1 + log (MarkedComparison.period (Fintype.card (Option ι)) X) :=
    add_nonneg zero_le_one (log_natCast_nonneg _)
  have hL' : 0 ≤ (1 + log X) ^ Fintype.card κ :=
    pow_nonneg (add_nonneg zero_le_one (log_natCast_nonneg _)) _
  have ha := first_budget I.hF h.cells hL h.period H.hP h.hughes (Nat.cast_nonneg X)
    H.quadratic (amplitude_nonneg _ _ _) H.amplitude_le n₁ h₁ H.hJ
  have hb := second_budget (Nat.cast_nonneg _) h.pieces (Nat.cast_nonneg X) hL' H.linear
    I.hF h.cells (cramer_nonneg small_prime) H.cramer_le h.bv
    ((truncation_le w I.order).trans h.factorial) H.tail n₂ h₂ H.hP
  unfold Inputs.cost firstCost secondCost unitError
  rw [h.hA]
  exact (add_le_add ha hb).trans_eq (by ring)

end Chart

theorem Scale.repeat {X w w₀ t : ℕ} {s : ℤ} {P J : ℝ} (H : Scale X w s t P J)
    (hw : P ^ 2 ≤ w₀) : repeatCost s X w w₀ t P ≤ 3 * X * J^2 / P :=
  repeat_budget H.hP (Nat.cast_nonneg X) H.quadratic (amplitude_nonneg _ _ _) H.amplitude_le H.hJ hw

end BeyondBox.MarkedComparison
