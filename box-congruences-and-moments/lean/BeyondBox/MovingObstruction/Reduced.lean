module

public import BeyondBox.MovingObstruction.Threshold
public import BeyondBox.Obstruction.Type

/-!
# Agreement with the reduced-fraction definition of the exponent
-/

@[expose] public section

noncomputable section

open Filter Real BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.MovingObstruction

variable {α p : ℝ}

/-- The extended-real supremum on reduced fractions used in the centers theorem. -/
def reducedExponent (α : ℝ) : EReal :=
  sSup {x : EReal | ∃ p : ℝ, x = p ∧ Spectrum.precise α p}

/-- Reducing a good approximation does not spoil its precision. For
exponents greater than one the reduced denominators escape to infinity. -/
theorem reduce_fractions (hα : Irrational α) (hp : 1 < p)
    (hf : ∃ᶠ n : ℕ in atTop, ∃ a : ℤ, α ≠ a / n ∧ |α - a / n| < (n : ℝ) ^ (-p)) :
    Spectrum.precise α p := by
  apply frequently_atTop.mpr
  intro D
  have he := ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop).eventually
    (Limit.escape hα D)
  obtain ⟨n, ⟨a, _, ha⟩, hn, hn'⟩ :=
    (hf.and_eventually ((eventually_gt_atTop 0).and he)).exists
  let r := Rat.divInt a n
  have hr : (r : ℝ) = a / n := by
    unfold r
    rw [← Rat.intCast_div_eq_divInt, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast,
      Int.cast_natCast]
  rw [← hr] at ha
  have hd : r.den ≤ n := by
    exact_mod_cast Int.le_of_dvd (Int.natCast_pos.mpr hn) (Rat.den_dvd a n)
  have hd' : (r.den : ℝ) ≤ n := by exact_mod_cast hd
  have hpos : 0 < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
  have hden : D ≤ r.den := by
    apply hn' r
    change |α * r.den - r.num| ≤ 1 / (n : ℝ) ^ (p - 1)
    calc
      _ = |α - r| * r.den := by
        conv_rhs => rw [← abs_of_pos hpos, ← abs_mul, Rat.cast_def, sub_mul,
          div_mul_cancel₀ _ hpos.ne']
      _ ≤ (n : ℝ) ^ (-p) * n := mul_le_mul ha.le hd' hpos.le (by positivity)
      _ = 1 / (n : ℝ) ^ (p - 1) := by
        rw [rpow_sub (by positivity), rpow_one, rpow_neg (by positivity), one_div, inv_div]
        ring
  refine ⟨r.den, hden, r.num, r.reduced.symm, ?_⟩
  rw [← Rat.cast_def]
  exact ha.trans_le (rpow_le_rpow_of_nonpos hpos hd' (by linarith))

theorem exponent_eq_reduced (hα : Irrational α) :
    Limit.exponent α = reducedExponent α := by
  apply le_antisymm
  · by_contra! h
    have hm := max_lt h ((EReal.coe_lt_coe_iff.mpr
      (by norm_num : (1 : ℝ) < 2)).trans_le (two_le_exponent hα))
    obtain ⟨_, ⟨p, rfl, hf⟩, hp⟩ := lt_sSup_iff.mp hm
    have hprec := reduce_fractions hα
      (EReal.coe_lt_coe_iff.mp ((le_max_right _ _).trans_lt hp)) hf
    apply ((le_max_left _ _).trans_lt hp).not_ge
    exact le_sSup (s := {x : EReal | ∃ p : ℝ, x = p ∧ Spectrum.precise α p}) ⟨p, rfl, hprec⟩
  apply sSup_le
  rintro _ ⟨p, rfl, hf⟩
  apply Limit.le_exponent
  refine ⟨1, hf.mono ?_⟩
  rintro n ⟨a, _, ha⟩
  refine ⟨a, ?_, by rwa [one_div, ← rpow_neg (by positivity)]⟩
  simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
    hα.ne_rat ((a : ℚ) / n)

end BeyondBox.MovingObstruction
