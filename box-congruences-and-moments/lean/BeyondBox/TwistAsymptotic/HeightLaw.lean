module

public import BeyondBox.TwistAsymptotic.HeightMap
public import BeyondBox.TwistAsymptotic.Point
public import BeyondBox.TwistKummer.Canonical

/-!
# Concrete height data for a separable integral cubic
-/

@[expose] public section

noncomputable section

open Filter Topology BeyondBox.TwistKummer.Duplication
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- The projective duplication limit. The ordinate and twist do not
enter the quartic duplication law. -/
def canonicalHeight (A B : ℤ) (d : ℕ) (x : ℚ) : ℝ := canonical A B d x 0

variable {A B : ℤ}

theorem height_zero_of_infinity (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (d : ℕ) (x : ℚ) (k : ℕ) (hv : (double A B)^[k] ![x, 1] 1 = 0) :
    canonicalHeight A B d x = 0 := by
  have hz := (canonical_limit h d x 0).comp (tendsto_add_atTop_nat k)
  have hh : Tendsto (fun _n : ℕ => (0 : ℝ)) atTop (𝓝 (2 * canonical A B d x 0)) := by
    refine hz.congr' (Eventually.of_forall fun n => ?_)
    change (1 / 4 : ℝ) ^ (n+k) * Height.logHeight ((double A B)^[n+k] ![x, 1]) = 0
    rw [Function.iterate_add_apply, HeightMap.iterate_infinity A B _ hv, mul_zero]
  have he := tendsto_nhds_unique hh tendsto_const_nhds
  unfold canonicalHeight
  linarith

theorem canonical_translate (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (d : ℕ) (x r : ℚ) (hr : cubic A B r = 0) (hx : x ≠ r) :
    canonicalHeight A B d (translateX A r x) = canonicalHeight A B d x := by
  have hs := simpleRoots_of_disc (A := A) (B := B) (by exact_mod_cast h)
  have hz := (canonical_limit h d x 0).comp (tendsto_add_atTop_nat 1)
  have hu := (canonical_limit h d (translateX A r x) 0).comp (tendsto_add_atTop_nat 1)
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  refine tendsto_nhds_unique (hu.congr' ?_) hz
  filter_upwards with n
  exact congrArg (fun z : ℝ => (1 / 4 : ℝ) ^ (n+1) * z)
    (HeightMap.translate_iter hs hr hx n)

theorem canonical_data (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ HeightData A B (canonicalHeight A B) C ∧
      ∀ d x, canonicalHeight A B d x ≤ Real.log (naive x) / 2 + C := by
  obtain ⟨C, hc, hu⟩ := uniform h
  have hdiff (d : ℕ) (x : ℚ) :
      |2 * canonicalHeight A B d x - Real.log (naive x)| ≤ C / 3 := by
    have hi := estimate hc (hu x) (canonical_limit h d x 0)
    rw [sequence_zero] at hi
    exact hi
  refine ⟨C / 6, by positivity, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro d _ _ x _ _
    linarith [(abs_le.mp (hdiff d x)).1]
  · intro d _ _ x hx
    apply height_zero_of_infinity h d x 1
    exact HeightMap.through_root ![x, 1] hx (by simp)
  · intro d _ _ x _ r _ hr hx
    exact canonical_translate h d x r hr hx
  · intro d _ _ x _ r _ hr hx he
    exact height_zero_of_infinity h d x 2 (HeightMap.fixed_through_root hr hx he)
  · intro d x
    linarith [(abs_le.mp (hdiff d x)).2]

end BeyondBox.TwistAsymptotic
