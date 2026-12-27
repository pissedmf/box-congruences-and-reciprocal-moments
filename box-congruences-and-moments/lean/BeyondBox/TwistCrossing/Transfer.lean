module

public import BeyondBox.TwistCrossing.Error
public import BeyondBox.TwistExtended.Main

/-!
# Passing from directions to twists with the weak parameter estimate
-/

@[expose] public section

noncomputable section

open Filter Finset OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.TwistCrossing

open BeyondBox.TwistAsymptotic BeyondBox.TwistCensus.Branch
open scoped Topology

variable {A B : ℤ} {hd : 4*A^3+27*B^2 ≠ 0} {α α₁ α₂ : ℝ}

private theorem lower (hd : 4*A^3+27*B^2 ≠ 0) (α X : ℝ) :
    (branchCount A B : ℝ) * countN A B α X ≤ countA A B α X :=
  count_lower (D := positiveTwists X) (S := rows A B α X) (branches_exact A B)
    (fun _ hd' => pointRows_eligible (height_data hd) (branches_exact A B) hd')

/-- The upper error at the second threshold and the exact lower bound at
the first suffice. The error tends to zero relative to the main scale. -/
theorem gain_of_crossing (D : PairGeometry hd) (v : TruncatedHeightInequality)
    (ha : 1 / 8 ≤ α₁) (hab : α₁ < α₂) (hb : α₂ ≤ 0.1252)
    (hc : CrossingData A B α₁ α₂ (factorCount A B - 1)) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ X in atTop,
      u * mainScale (factorCount A B + 1) X ≤ countN A B α₂ X - countN A B α₁ X := by
  obtain ⟨c, hc', hg⟩ := crossing_directions (height_data hd)
    (fun d _ _ x _ _ => height_upper hd d x) (by linarith) hab hc
  have hn : 0 < factorCount A B := factors_pos A B
  rw [show factorCount A B - 1 + 2 = factorCount A B + 1 by omega] at hg
  obtain ⟨C, he⟩ := D.error v (show 0 < α₂ by linarith) (by linarith)
  have hw : 0 < (branchCount A B : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have ht := power_log_negligible (show (2/5 : ℝ) < 1/2 by norm_num)
    C 0 (factorCount A B + 1)
  refine ⟨(c / 2) / (branchCount A B : ℝ), by positivity, ?_⟩
  filter_upwards [hg, he, eventually_mainScale_pos (factorCount A B + 1),
    (tendsto_order.mp ht).2 _ (half_pos hc')] with X hdir herr hp hx
  change c * mainScale (factorCount A B + 1) X ≤ countA A B α₂ X - countA A B α₁ X at hdir
  rw [pow_zero, mul_one, div_lt_iff₀ hp] at hx
  rw [div_mul_eq_mul_div, div_le_iff₀ hw]
  linarith [(abs_le.mp herr).2, lower hd α₁ X]

/-- The same projection bound removes the uncut parameter windows from
the longer one-point asymptotic. -/
theorem extended_one_point (hd : 4*A^3+27*B^2 ≠ 0)
    (F : TwistEuler.Dedekind (colors hd).r (colors hd).bad)
    (M : TwistLong.Presentation A B) (D : PairGeometry hd)
    (v : TruncatedHeightInequality) (ha : 0 < α) (hb : α ≤ 1/8) :
    Tendsto (fun X => countN A B α X / predicted A B (TwistFrames.shortConstant hd F) α X)
      atTop (𝓝 1) := by
  have hA := TwistExtended.extended_directional hd F M v ha hb
  have hw : 0 < (branchCount A B : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  obtain ⟨C, he⟩ := D.error v ha (by linarith)
  rw [mul_assoc] at hA
  refine ratio_one (n := factorCount A B) (F := countN A B α)
    (factors_pos A B) (branchCount_le A B) (TwistFrames.shortConstant_pos hd F) ha hb ?_
  refine direction_transfer hw hA
    (power_log_negligible (show (2/5 : ℝ) < 1/2 by norm_num) C 0 (factorCount A B + 1)) ?_
  filter_upwards [he] with X hx
  rw [pow_zero, mul_one]
  exact ⟨lower hd α X, by linarith [(abs_le.mp hx).2]⟩

end BeyondBox.TwistCrossing
