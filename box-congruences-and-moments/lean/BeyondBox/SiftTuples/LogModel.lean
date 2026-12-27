module

public import BeyondBox.SiftTuples.Evaluation
public import BeyondBox.SiftTuples.Scales

/-!
# Every logarithmic saving for the weighted model under scalar growth inequalities
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

namespace ModelData

variable {ι : Type*} [Fintype ι] [Nonempty ι] {U : Finset ℕ} {P : ι → Finset ℕ}
  {a b : ι → ℕ} {w C q r : ℕ} {s : ℤ}
  (D : ModelData P U a b w C q r s)

/-- Explicit scalar requirements on the cutoff and the one-dimensional sieves. -/
structure Scale (H : ι → ℝ) (L A : ℝ) : Prop where
  positive : 0 < L
  geometric : UniformData D.localData H L (A + 1)
  mertens : mertensProduct w ≤ L
  large : 2 * (r:ℝ) + 10 * (Fintype.card ι:ℝ) + 4 ≤ w * L ^ (-(A+1))

variable {D} {H : ι → ℝ} {L A : ℝ} (g : D.Scale H L A)

include g

omit [Nonempty ι] in
theorem Scale.volume_le : volume a b ≤ ∏ i, H i :=
  prod_le_prod₀ (fun i _ => sub_nonneg.mpr (by exact_mod_cast D.hab i))
    (fun i _ => g.geometric.major i)

omit [Nonempty ι] in
theorem Scale.gain {x : ℝ} (hx : x ≤ L ^ (-(A+1))) :
    x * mertensProduct w ≤ L ^ (-A) := by
  refine (mul_le_mul hx g.mertens (mertensProduct_pos _).le
    (Real.rpow_nonneg g.positive.le _)).trans_eq ?_
  rw [← Real.rpow_add_one g.positive.ne', show -(A + 1) + 1 = -A by ring]

omit [Nonempty ι] in
theorem Scale.tail_le {x : ℝ} (h : x ≤ 2 * (r:ℝ) + 10 * (Fintype.card ι:ℝ) + 4) :
    x / w ≤ L ^ (-(A+1)) := by
  rw [div_le_iff₀ (by exact_mod_cast D.cutoffPos : (0:ℝ) < w), mul_comm]
  exact h.trans g.large

omit [Nonempty ι] in
theorem Scale.seriesCost :
    seriesError (Fintype.card ι) w r ≤ 2 * L ^ (-A) := by
  rw [seriesError, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (g.gain (g.tail_le (by linarith [show (0:ℝ) ≤ Fintype.card ι by positivity])))
    (by norm_num)

theorem Scale.absoluteCost :
    D.absoluteError ≤ (12 * (Fintype.card ι:ℝ) + 2) * (∏ i, H i) * L ^ (-A) := by
  have h₀ : 0 ≤ volume a b := volume_nonneg D.hab
  have h₁ : 0 ≤ (∏ i, H i) := prod_nonneg fun i _ => (g.geometric.length i).le
  have ht : eulerError w r 4 * mertensProduct w ≤ L ^ (-A) := by
    exact g.gain (g.tail_le (by linarith [show (0:ℝ) ≤ Fintype.card ι by positivity]))
  have hc := box_log_bound D.prime D.hab D.localData g.positive g.geometric
  have hm := mul_le_mul_of_nonneg_left hc (mertensProduct_pos w).le
  have hx := mul_le_mul_of_nonneg_left (g.gain (x := L^(-(A+1))) le_rfl)
    (by positivity : 0 ≤ 12 * (Fintype.card ι:ℝ) * ∏ i, H i)
  have hv := mul_le_mul_of_nonneg_left ht h₀
  have hs := mul_le_mul_of_nonneg_right g.volume_le (Real.rpow_nonneg g.positive.le (-A))
  unfold absoluteError
  linarith

/-- Absolute discrepancies of every finite marginal, uniformly in the
label type and projection. -/
theorem Scale.joint {γ : Type*} (Y : Finset γ) (f : Evidence ι U C → γ) :
    (∑ y ∈ Y, |push (box a b) (fun x => f (separate D.common C (record P C x)).1)
        (modelOnBox q s) y -
      volume a b * singularSeries q s (Fintype.card ι) *
        push univ f (jointLaw (localKinds U q s) (fun _ => True)) y|) ≤
      (12 * (Fintype.card ι:ℝ) + 5) * (∏ i, H i) * L ^ (-A) := by
  have h₀ : 0 ≤ volume a b := volume_nonneg D.hab
  have hs := mul_le_mul_of_nonneg_right g.volume_le (Real.rpow_nonneg g.positive.le (-A))
  have ht : mertensProduct w * (8 * (Fintype.card ι : ℝ) / w) ≤ L ^ (-A) := by
    rw [mul_comm]
    exact g.gain (g.tail_le (by
      linarith [show (0:ℝ) ≤ Fintype.card ι by positivity, show (0:ℝ) ≤ r by positivity]))
  refine (D.joint Y f).trans ?_
  linarith [g.absoluteCost, mul_le_mul_of_nonneg_left (add_le_add ht g.seriesCost) h₀]

theorem Scale.plain :
    |(∑ x ∈ box a b, modelOnBox q s x) - volume a b * singularSeries q s (Fintype.card ι)| ≤
      (12 * (Fintype.card ι:ℝ) + 4) * (∏ i, H i) * L ^ (-A) := by
  refine D.plain.trans ?_
  have hs := mul_le_mul_of_nonneg_right g.volume_le (Real.rpow_nonneg g.positive.le (-A))
  linarith [g.absoluteCost, mul_le_mul_of_nonneg_left g.seriesCost (volume_nonneg D.hab)]

end ModelData

end BeyondBox.SiftTuples
