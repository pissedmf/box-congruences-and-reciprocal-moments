module

public import BeyondBox.MovingSupports.Light
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# A height bound for a fixed principal open
-/

@[expose] public section

noncomputable section

open Finset Filter Real MvPolynomial
open scoped Classical

namespace BeyondBox.MovingSupports

variable {J P : Type} {C : ℝ} {N : ℕ}

/-- An integral polynomial in coordinates of polynomial height has
polynomial height, with the same exponent over the entire chart. -/
theorem integral_eval_bound (hC : 0 ≤ C) (q : MvPolynomial J ℤ) :
    ∃ D : ℝ, C ≤ D ∧ ∀ X : ℝ, 2 ≤ X → ∀ u : J → ℤ,
      (∀ j, |(u j : ℝ)| ≤ X^C) → |(eval u q : ℝ)| ≤ X^D := by
  induction q using MvPolynomial.induction_on with
  | C z =>
    obtain ⟨d,hd,hd'⟩ := ((eventually_ge_atTop C).and
      ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).eventually_ge_atTop
        |(z : ℝ)|)).exists
    refine ⟨d,hd,fun X hX u _ ↦ ?_⟩
    rw [eval_C]
    exact hd'.trans (rpow_le_rpow (by norm_num) hX (hC.trans hd))
  | add q r hq hr =>
    obtain ⟨d,hd,h⟩ := hq
    obtain ⟨e,he,h'⟩ := hr
    refine ⟨max d e + 1,by linarith [le_max_left d e],fun X hX u hu ↦ ?_⟩
    have h₁ : 1 ≤ X := by linarith
    have h₂ : 0 < X := by linarith
    rw [map_add,Int.cast_add]
    refine (abs_add_le _ _).trans ?_
    calc
      _ ≤ X^(max d e) + X^(max d e) := add_le_add
        ((h _ hX _ hu).trans (rpow_le_rpow_of_exponent_le h₁ (le_max_left _ _)))
        ((h' _ hX _ hu).trans (rpow_le_rpow_of_exponent_le h₁ (le_max_right _ _)))
      _ = X^(max d e)*2 := by ring
      _ ≤ X^(max d e)*X := mul_le_mul_of_nonneg_left hX (by positivity)
      _ = X^(max d e + 1) := by rw [rpow_add h₂,rpow_one]
  | mul_X q i hq =>
    obtain ⟨d,hd,h⟩ := hq
    refine ⟨d+C,by linarith,fun X hX u hu ↦ ?_⟩
    have h₁ : 0 < X := by linarith
    rw [map_mul,eval_X,Int.cast_mul,abs_mul,rpow_add h₁]
    exact mul_le_mul (h _ hX _ hu) (hu i) (abs_nonneg _) (by positivity)

/-- Choose one chart exponent before the sample, prime and
interpolation degree. The polynomial includes the parameter and
site denominators as well as the principal-open condition. -/
theorem principal_chart (hC : 0 ≤ C) (q : MvPolynomial J ℤ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (X : ℝ), 2 ≤ X → ∀ (R : Reductions P N)
      (A : Finset P) (primes : Finset ℕ) (d : P → ℤ) (v : P → Fin N → ℤ)
      (coords : P → Fin N → ℚ) (u : P → J → ℤ),
    (∀ x ∈ A, d x ≠ 0) →
    (∀ x ∈ A, |(d x : ℝ)| ≤ X^C) →
    (∀ x ∈ A, ∀ j, |(v x j : ℝ)| ≤ X^C) →
    (∀ x j, (v x j : ℚ) / d x = coords x j) →
    Set.InjOn coords (A : Set P) →
    (∀ p ∈ primes, ∀ x ∈ A, R.good p x → (d x : ZMod p) ≠ 0) →
    (∀ p ∈ primes, ∀ x ∈ A, R.good p x → ∀ j,
      (v x j : ZMod p) = (d x : ZMod p) * R.point p x j) →
    (∀ x ∈ A, ∀ j, |(u x j : ℝ)| ≤ X^C) →
    (∀ x ∈ A, eval (u x) q ≠ 0) →
    (∀ p ∈ primes, ∀ x ∈ A, (eval (u x) q : ZMod p) ≠ 0 → R.good p x) →
    ∃ B : Chart R A primes X D, B.coord = coords := by
  obtain ⟨D,hD,h⟩ := integral_eval_bound hC q
  refine ⟨D,hC.trans hD,?_⟩
  intro X hX R A primes d v coords u hd hbd hb hc hinj hunit hred hu hq hgood
  have hle := rpow_le_rpow_of_exponent_le (show 1 ≤ X by linarith) hD
  have hdist (x : P) (hx : x ∈ A) (y : P) (hy : y ∈ A) (hne : x ≠ y) :
      ∃ j, v x j * d y ≠ v y j * d x := by
    by_contra! he
    refine hne (hinj hx hy ?_)
    funext j
    rw [← hc,← hc,div_eq_div_iff (Int.cast_ne_zero.mpr (hd x hx))
      (Int.cast_ne_zero.mpr (hd y hy))]
    exact_mod_cast he j
  refine ⟨⟨d,v,hd,fun x hx ↦ (hbd x hx).trans hle,
    fun x hx j ↦ (hb x hx j).trans hle,hdist,hunit,hred,?_⟩,?_⟩
  · intro x hx
    refine ⟨eval (u x) q,hq x hx,h X hX _ (hu _ hx),?_⟩
    intro p hp hn
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (not_ne_iff.mp (fun he ↦ hn (hgood p hp x hx he)))
  exact funext fun x ↦ funext fun j ↦ hc x j

end BeyondBox.MovingSupports
