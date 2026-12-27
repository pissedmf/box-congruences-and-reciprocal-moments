module

public import BeyondBox.SymmetricCover.Area
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Reducing the real volume to three intervals in the square coordinate
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped ENNReal

def squareWeight (s : ℝ) : ℝ :=
  s ^ (-(1 / 2 : ℝ)) * |s - 1| ^ (-(4 / 7 : ℝ)) * |4 * s - 31| ^ (-(3 / 7 : ℝ))

def squareMass (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (squareWeight s)

theorem integrand_split (t : ℝ) :
    integrand t = |t ^ 2 - 1| ^ (-(4 / 7 : ℝ)) * |4 * t ^ 2 - 31| ^ (-(3 / 7 : ℝ)) := by
  rw [integrand, delta, one_pow, mul_one, abs_mul, abs_pow, abs_pow,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (abs_nonneg _),
    ← Real.rpow_natCast_mul (abs_nonneg _)]
  norm_num

theorem square_density {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal |2 * t| * squareMass (t ^ 2) =
      ENNReal.ofReal (integrand t) + ENNReal.ofReal (integrand t) := by
  have h : (t ^ 2) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
    rw [← Real.rpow_natCast_mul ht.le, show ((2 : ℕ) : ℝ) * -(1 / 2) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [abs_of_pos (by positivity : 0 < 2 * t), squareMass, squareWeight, h,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by unfold integrand; positivity)
      (by unfold integrand; positivity), integrand_split]
  congr 1
  field_simp
  ring

theorem real_even :
    (∫⁻ t : ℝ in Iio 0, ENNReal.ofReal (integrand t)) =
      ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (integrand t) := by
  have e : (fun t : ℝ => -t) '' Ioi 0 = Iio 0 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact neg_neg_of_pos hx
    · intro ht
      exact ⟨-t, neg_pos.mpr ht, neg_neg t⟩
  have hd (x : ℝ) (_ : x ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun t : ℝ => -t) (-1) (Ioi 0) x :=
    (hasDerivAt_id' x).neg.hasDerivWithinAt
  rw [← e, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd
    (fun _ _ _ _ h => neg_injective h)]
  simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, integrand_split, neg_sq]

theorem square_integral : volume region = ∫⁻ s in Ioi (0 : ℝ), squareMass s := by
  have e : (fun t : ℝ => t ^ 2) '' Ioi 0 = Ioi 0 := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact pow_pos hx 2
    · intro hs
      exact ⟨Real.sqrt s, Real.sqrt_pos.mpr hs, Real.sq_sqrt (le_of_lt hs)⟩
  have hd (x : ℝ) (_ : x ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * x) (Ioi 0) x := by
    simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt (s := Ioi 0)
  have hi : InjOn (fun t : ℝ => t ^ 2) (Ioi 0) := by
    intro x hx y hy he
    exact (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp he
  have ha : Measurable (fun t : ℝ => ENNReal.ofReal (integrand t)) := by
    unfold integrand delta
    fun_prop
  rw [← e, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi,
    area_formula, ← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))),
    compl_Ioi, ← Measure.restrict_congr_set Iio_ae_eq_Iic, real_even,
    ← lintegral_add_left ha]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (square_density ht).symm

theorem split_mass {a b : ℝ} (h : a ≤ b) :
    (∫⁻ s in Ioi a, squareMass s) =
      (∫⁻ s in Ioo a b, squareMass s) + ∫⁻ s in Ioi b, squareMass s := by
  have hd : Disjoint (Ioc a b) (Ioi b) :=
    Set.disjoint_left.mpr fun {_} ht ht' => (not_lt.mpr ht.2) ht'
  rw [← Ioc_union_Ioi_eq_Ioi h, lintegral_union measurableSet_Ioi hd,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]

end BeyondBox.SymmetricCover
