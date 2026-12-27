module

public import BoxMoments.Birational.Spread
public import Mathlib.Tactic.Linarith

/-!
# Ample heights on a rational inverse chart
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Real Height MvPolynomial

section

variable {J : Type*} [Fintype J]

/-- Each singleton coordinate of the multiplication table of the
pairs `[x j : 1]` is one of the original coordinates. -/
theorem projective_le_sum (x : J → ℚ) :
    logHeight x ≤ ∑ j, logHeight₁ (x j) := by
  let y : J → Fin 2 → ℚ := fun j => ![x j, 1]
  have hy (j : J) : y j ≠ 0 := fun h => by
    have he := congrFun h 1
    simp [y] at he
  let f : (J → Fin 2) → ℚ := fun t => ∏ j, y j (t j)
  let u : J → J → Fin 2 := fun j k => if k = j then 0 else 1
  have hf : x = f ∘ u := by
    funext j
    simp only [Function.comp_apply, f]
    rw [prod_eq_single_of_mem j (mem_univ j)]
    · simp [u, y]
    · intro k _ hk
      simp [u, y, hk]
  have he : logHeight f = ∑ j, logHeight₁ (x j) := by
    simp only [logHeight₁_eq_logHeight]
    exact logHeight_fun_prod_eq (ι := fun _ : J => Fin 2) hy
  exact (congrArg logHeight hf).le.trans ((logHeight_comp_le u f).trans he.le)

end

open BoxMoments.Geometry

variable {s : ℕ} {Y : FixedPair}

def inputHeight (t : Fin s → ℚ) := ∑ i, logHeight₁ (t i)

theorem inputHeight_nonneg (t : Fin s → ℚ) : 0 ≤ inputHeight t :=
  sum_nonneg fun _ _ => zero_le_logHeight₁ _

/-- Here a linear bound with arbitrary fixed slope suffices, avoiding
a homogenization and allowing independent rational denominators. -/
theorem polynomial_height (p : MvPolynomial (Fin s) ℚ) :
    ∃ m b : ℝ, 0 ≤ m ∧ ∀ t : Fin s → ℚ,
      logHeight₁ (eval t p) ≤ m * inputHeight t + b := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, logHeight₁ a, le_rfl, by simp⟩
  | add p q hp hq =>
    obtain ⟨m, b, hm, h⟩ := hp
    obtain ⟨n, c, hn, g⟩ := hq
    refine ⟨m + n, totalWeight ℚ * log 2 + b + c, add_nonneg hm hn, fun t => ?_⟩
    rw [map_add]
    linarith only [logHeight₁_add_le (eval t p) (eval t q), h t, g t]
  | mul_X p i hp =>
    obtain ⟨m, b, hm, h⟩ := hp
    refine ⟨m + 1, b, by positivity, fun t => ?_⟩
    rw [map_mul, eval_X]
    have hi : logHeight₁ (t i) ≤ inputHeight t :=
      single_le_sum (f := fun j => logHeight₁ (t j))
        (fun _ _ => zero_le_logHeight₁ _) (mem_univ i)
    linarith only [logHeight₁_mul_le (eval t p) (t i), h t, hi]

abbrev Affine (Y : FixedPair) (s : ℕ) :=
  BoxMoments.Birational.Chart Y (MvPolynomial (Fin s) ℚ)

/-- A regular coordinate in the localization can only introduce powers
of the fixed denominator. -/
theorem regular_height (U : Affine Y s) (a : U.A) :
    ∃ m b : ℝ, 0 ≤ m ∧ ∀ (t : Fin s → ℚ) (ht : eval t U.d ≠ 0),
      logHeight₁ (U.read ⟨eval t, ht⟩ a) ≤ m * inputHeight t + b := by
  obtain ⟨k, p, hk⟩ := IsLocalization.Away.surj U.d a
  obtain ⟨m, b, hm, h⟩ := polynomial_height p
  obtain ⟨n, c, hn, g⟩ := polynomial_height U.d
  refine ⟨m + k * n, b + k * c, by positivity, fun t ht => ?_⟩
  let f : U.Point := ⟨eval t, ht⟩
  have he : U.read f a * eval t U.d ^ k = eval t p := by
    have hi := congrArg (U.read f) hk
    rw [map_mul, map_pow, U.read_map, U.read_map] at hi
    exact hi
  have hd := (eq_div_iff (pow_ne_zero k ht)).mpr he
  rw [show (⟨eval t, ht⟩ : U.Point) = f by rfl, hd, div_eq_mul_inv]
  have h₁ := logHeight₁_mul_le (eval t p) ((eval t U.d ^ k)⁻¹)
  rw [logHeight₁_inv, logHeight₁_pow] at h₁
  linarith only [h₁, h t, mul_le_mul_of_nonneg_left (g t) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

open BoxMoments.LocalHeights BoxMoments.Sections

/-- A fixed projective embedding gives one ample bound on the whole
chosen principal open. Its coordinates need not be integral. -/
structure Ample (U : Affine Y s) where
  metric : Y.datum.Point → Frame
  reads : ∀ y, total (metric y) = Y.hA y
  embedding : BoxMoments.Birational.Embedding U metric

theorem Ample.upper {U : Affine Y s} (E : Ample U) :
    ∃ m b : ℝ, 0 < m ∧ ∀ (t : Fin s → ℚ) (ht : eval t U.d ≠ 0),
      Y.hA (U.point ⟨eval t, ht⟩) ≤ m * inputHeight t + b := by
  choose m b hm h using fun i => regular_height U (E.embedding.b i)
  obtain ⟨B, -, hc⟩ := E.embedding.compare.upper
  have h₀ : 0 ≤ ∑ i, m i := sum_nonneg fun i _ => hm i
  refine ⟨(∑ i, m i) + 1, (∑ i, b i) + B, by positivity, fun t ht => ?_⟩
  let f : U.Point := ⟨eval t, ht⟩
  have h₁ := hc f
  simp only [Function.comp_apply, E.reads, total_primitive] at h₁
  have h₂ := projective_le_sum (fun i => U.read f (E.embedding.b i))
  have h₃ := sum_le_sum (s := univ) (fun i _ => h i t ht)
  rw [sum_add_distrib, ← sum_mul] at h₃
  change Y.hA (U.point f) ≤ _
  change (∑ i, logHeight₁ (U.read f (E.embedding.b i))) ≤ _ at h₃
  linarith only [h₁, h₂, h₃, inputHeight_nonneg t]

end BeyondBox.RadicalBound
