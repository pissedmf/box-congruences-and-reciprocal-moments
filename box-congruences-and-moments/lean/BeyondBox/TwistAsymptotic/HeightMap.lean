module

public import BeyondBox.TwistAsymptotic.Lines
public import BeyondBox.TwistKummer.Duplication

/-!
# Translation invariance from the homogeneous duplication quartics
-/

@[expose] public section

noncomputable section

open Height BeyondBox.TwistKummer.Duplication
open scoped Classical

namespace BeyondBox.TwistAsymptotic

namespace HeightMap

variable {A B : ℤ} {x r : ℚ}

theorem double_smul (A B : ℤ) (s : ℚ) (z : Fin 2 → ℚ) :
    double A B (s • z) = s ^ 4 • double A B z := by
  funext i
  fin_cases i <;> simp [double] <;> ring

theorem iterate_smul (A B : ℤ) (s : ℚ) (hs : s ≠ 0) (z : Fin 2 → ℚ) (n : ℕ) :
    logHeight ((double A B)^[n] (s • z)) = logHeight ((double A B)^[n] z) := by
  induction n generalizing s z with
  | zero => exact logHeight_smul_eq_logHeight z hs
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, double_smul]
    exact ih _ (pow_ne_zero _ hs) _

/-- Translating by the 2-torsion point above r leaves the doubled
direction unchanged. Both sides use homogeneous coordinates. -/
theorem double_translate (hr : cubic A B r = 0) (hx : x ≠ r) :
    (x - r) ^ 4 • double A B ![translateX A r x, 1] =
      (3 * r ^ 2 + A) ^ 2 • double A B ![x, 1] := by
  have hb : (B : ℚ) = -(r ^ 3 + A * r) := by unfold cubic at hr; linarith
  rw [← double_smul]
  have he : (x - r) • ![translateX A r x, 1] = ![r * x + (2 * r ^ 2 + A), x - r] := by
    funext i
    fin_cases i <;> simp [translateX, mul_div_cancel₀ _ (sub_ne_zero.mpr hx)]
  rw [he]
  funext i
  fin_cases i <;> simp [double, hb] <;> ring

theorem translate_iter (hs : SimpleRoots A B) (hr : cubic A B r = 0) (hx : x ≠ r) (n : ℕ) :
    logHeight ((double A B)^[n+1] ![translateX A r x, 1]) =
      logHeight ((double A B)^[n+1] ![x, 1]) := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
    ← iterate_smul A B _ (pow_ne_zero 4 (sub_ne_zero.mpr hx)), double_translate hr hx,
    iterate_smul _ _ _ (pow_ne_zero 2 (hs r hr))]

theorem through_root (z : Fin 2 → ℚ) (hr : cubic A B r = 0) (hz : z 0 = r * z 1) :
    double A B z 1 = 0 := by
  have hb : (B : ℚ) = -(r ^ 3 + A * r) := by unfold cubic at hr; linarith
  change 4 * z 1 * (z 0 ^ 3 + (A : ℚ) * z 0 * z 1 ^ 2 + (B : ℚ) * z 1 ^ 3) = 0
  rw [hz, hb]
  ring

theorem fixed_through_root (hr : cubic A B r = 0) (hx : x ≠ r)
    (h : translateX A r x = x) : (double A B)^[2] ![x, 1] 1 = 0 := by
  have hb : (B : ℚ) = -(r ^ 3 + A * r) := by unfold cubic at hr; linarith
  have he : x ^ 2 - 2 * r * x - (2 * r ^ 2 + A) = 0 := by
    unfold translateX at h
    linarith [(div_eq_iff (sub_ne_zero.mpr hx)).mp h]
  refine through_root (double A B ![x, 1]) hr ?_
  rw [← sub_eq_zero]
  calc
    _ = (x ^ 2 - 2 * r * x - (2 * r ^ 2 + A)) ^ 2 := by simp [double, hb]; ring
    _ = 0 := by rw [he]; norm_num

theorem infinity_zero (z : Fin 2 → ℚ) (hz : z 1 = 0) : logHeight z = 0 := by
  have h : z = ![z 0, 0] := by
    funext i
    fin_cases i
    · rfl
    · exact hz
  conv_lhs => rw [h]
  rw [logHeight_cons_cons_zero]
  exact logHeight_eq_zero_of_subsingleton _

theorem iterate_infinity (A B : ℤ) (z : Fin 2 → ℚ) (hz : z 1 = 0) (n : ℕ) :
    logHeight ((double A B)^[n] z) = 0 := by
  apply infinity_zero
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp [double, ih]

end HeightMap

end BeyondBox.TwistAsymptotic
