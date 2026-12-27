module

public import BeyondBox.MomentGeometry.Records
public import BeyondBox.Height.Truncation

/-!
# The height saving for one auxiliary affine congruence
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BoxMoments.Geometry BeyondBox.Height BeyondBox.MomentGeometry.Selection
open scoped Classical

namespace BeyondBox.MomentGeometry.Arithmetic

variable {κ Ω : Type} [Fintype κ] {R : ℕ}
  {B C A D t σ f : ℝ} {P : Record κ R} {Y : Datum} {y : Y.Point}

def Gap (κ : Type) [Fintype κ] (B C σ t : ℝ) (R : ℕ) : Prop :=
  3 ≤ R ∧ B + Fintype.card (Option κ) * (B+1) + 2*C + 3 ≤ R * (σ-t)

theorem gap (κ : Type) [Fintype κ] (B C : ℝ) (h : t < σ) :
    ∃ R : ℕ, Gap κ B C σ t R := by
  obtain ⟨R,hr,hh⟩ := copies (sub_pos.mpr h)
    (B + Fintype.card (Option κ) * (B+1) + 2*C + 3)
  exact ⟨R,hr,by linarith⟩

/-- The geometric heights on the original model, together with the
pullback formula for blowing up the graph and the local height at ℓ.
The notation f is the height of the corrected original class. -/
structure Evaluation (Y : Datum) (y : Y.Point) (P : Record κ R)
    (B C A D σ t f : ℝ) where
  canonical : ℝ
  parameter : ℝ
  common : ℝ
  exceptional : ℝ
  count : Y.count y ≤ D
  ample : Y.ample y ≤ A * Real.log P.p + D
  base : parameter ≤ C * Real.log P.p + D
  principal : common ≤ Real.log P.p + D
  auxiliary : (P.ℓ:ℝ) ≤ Real.exp D * (P.p:ℝ)^B
  allocation : P.U = allotment P.p P.ℓ σ
  divisor : (∀ i, (value P.a (P.x i) : ZMod P.ℓ) = P.u i) →
    Real.log P.ℓ - D ≤ exceptional
  graph : canonical ≤ Y.canonical y - ((R:ℝ) - 1) * exceptional +
    ((∑ i, hInt (P.u i)) + ∑ j, hInt (P.a j)) + D
  main : f ≤ canonical + 2 * parameter + (1 + R * t) * common + D

theorem Evaluation.size (G : Evaluation Y y P B C A D σ t f) :
    Real.log P.ℓ ≤ B * Real.log P.p + D := by
  have hp : (0:ℝ) < P.p := Nat.cast_pos.mpr P.prime.out.pos
  have hl : (0:ℝ) < P.ℓ := Nat.cast_pos.mpr P.aux.out.pos
  have h := Real.log_le_log hl G.auxiliary
  rwa [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hp B).ne',
    Real.log_exp,Real.log_rpow hp,add_comm] at h

theorem Evaluation.saving (G : Evaluation Y y P B C A D σ t f) :
    Real.log P.U ≤ Real.log P.ℓ - σ * Real.log P.p := by
  have hp : (0:ℝ) < P.p := Nat.cast_pos.mpr P.prime.out.pos
  have hl : (0:ℝ) < P.ℓ := Nat.cast_pos.mpr P.aux.out.pos
  have hu : (P.U:ℝ) ≤ (P.ℓ:ℝ) * (P.p:ℝ)^(-σ) := by
    rw [G.allocation]
    exact Nat.floor_le (by positivity)
  have h := Real.log_le_log (Nat.cast_pos.mpr P.positive) hu
  rwa [Real.log_mul hl.ne' (Real.rpow_pos_of_pos hp _).ne',Real.log_rpow hp,
    neg_mul,← sub_eq_add_neg] at h

def constant (κ : Type) [Fintype κ] (R : ℕ) (t D η E : ℝ) :=
  E + (η + R + Fintype.card (Option κ) + 6 + R*t) * D

theorem Evaluation.negative (G : Evaluation Y y P B C A D σ t f)
    (hg : Gap κ B C σ t R) (ht : 0 ≤ t)
    {η E : ℝ} (he : 0 < η) (he' : η*A ≤ 1)
    (hv : Y.canonical y ≤ Y.count y + η*Y.ample y + E) :
    f ≤ -1 * Real.log P.p + constant κ R t D η E := by
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr P.prime.out.pos)
  have hr : (0:ℝ) ≤ R - (1:ℝ) := sub_nonneg.mpr (Nat.one_le_cast.mpr (by have := hg.1; omega))
  have h₁ := mul_le_mul_of_nonneg_left (G.divisor P.congruent) hr
  have h₂ := mul_le_mul_of_nonneg_left G.principal (show 0 ≤ 1 + R*t by positivity)
  have h₃ := mul_le_mul_of_nonneg_left G.ample he.le
  have h₄ := mul_le_mul_of_nonneg_right he' hl
  have h₅ := mul_le_mul_of_nonneg_right hg.2 hl
  have h₆ := mul_le_mul_of_nonneg_left G.size
    (show 0 ≤ (Fintype.card (Option κ):ℝ) + 1 by positivity)
  have h₇ := mul_le_mul_of_nonneg_left G.saving (Nat.cast_nonneg R)
  unfold constant
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,hv,G.count,G.main,G.base,G.graph,P.cost]

structure Heights (pairs : Datum → Prop) (l : Filter Ω) (z : Ω → Record κ R)
    (B C σ t : ℝ) (f : Ω → ℝ) where
  Y : Datum
  allowed : pairs Y
  y : Ω → Y.Point
  general : Tendsto y l Y.generic
  A : ℝ
  positive : 0 < A
  D : ℝ
  geometry : ∀ᶠ w in l, Nonempty (Evaluation Y (y w) (z w) B C A D σ t (f w))

theorem Heights.negative {pairs : Datum → Prop} {l : Filter Ω}
    {z : Ω → Record κ R} {g : Ω → ℝ}
    (H : Heights pairs l z B C σ t g) (hg : Gap κ B C σ t R) (ht : 0 ≤ t)
    (V : Truncated pairs) : Dominated l g (fun w => -1 * Real.log (z w).p) := by
  obtain ⟨η,he,he'⟩ := exists_rat_btwn (one_div_pos.mpr H.positive)
  obtain ⟨E,hE⟩ := V H.Y H.allowed η (by exact_mod_cast he)
  refine ⟨constant κ R t H.D η E,?_⟩
  filter_upwards [H.general.eventually hE,H.geometry] with w hw hh
  obtain ⟨G⟩ := hh
  exact G.negative hg ht he ((lt_div_iff₀ H.positive).mp he').le hw

end BeyondBox.MomentGeometry.Arithmetic
