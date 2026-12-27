module

public import BeyondBox.BilliardLaw.Tolerances

/-!
# Dyadic gauges and their smaller fixed shifts
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

/-- The gauge only needs to be specified from index one onward. -/
structure Gauge (ψ : ℕ → ℝ) : Prop where
  pos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n
  anti : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → ψ n ≤ ψ m

def dyadicTerm (ψ : ℕ → ℝ) (i : ℕ) : ℝ := ψ (2 ^ i) * density i ^ 2

def tolerance (ψ : ℕ → ℝ) (L i : ℕ) : ℝ :=
  min 1 (ψ (2 ^ (i + (L+1)))) / (100 * ((L : ℝ) + 1))

namespace Gauge

variable {ψ : ℕ → ℝ} (hψ : Gauge ψ)

include hψ

theorem dyadic_pos (i : ℕ) : 0 < ψ (2 ^ i) :=
  hψ.pos _ (one_le_pow₀ (by norm_num))

theorem dyadic_anti : Antitone (fun i : ℕ => ψ (2 ^ i)) := by
  intro i j h
  exact hψ.anti (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) h)

theorem tolerances (L : ℕ) : Tolerances (tolerance ψ L) := by
  constructor
  · intro i
    exact div_pos (lt_min zero_lt_one (hψ.dyadic_pos _)) (by positivity)
  · intro i
    unfold tolerance
    rw [div_le_iff₀ (by positivity)]
    exact (min_le_left _ _).trans (by linarith [Nat.cast_nonneg (α := ℝ) L])
  · intro i j hij
    exact div_le_div_of_nonneg_right (min_le_min le_rfl (hψ.dyadic_anti (Nat.add_le_add_right hij _)))
      (by positivity)

theorem nested {L M : ℕ} (h : L ≤ M) (i : ℕ) : tolerance ψ M i ≤ tolerance ψ L i := by
  have h₀ := hψ.dyadic_pos (i+(L+1))
  have h₁ := hψ.dyadic_anti (show i + (L+1) ≤ i + (M+1) by omega)
  unfold tolerance
  refine (div_le_div_of_nonneg_right (min_le_min le_rfl h₁) (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

theorem mass_diverges (hdiv : ¬ Summable (dyadicTerm ψ)) (L : ℕ) :
    ¬ Summable (scaleMass (tolerance ψ L)) := by
  intro hs
  let M := max 1 (ψ 1)
  have hm : 1 ≤ M := le_max_left _ _
  have h₁ (i : ℕ) : ψ (2 ^ i) ≤ M * min 1 (ψ (2 ^ i)) := by
    rcases le_total 1 (ψ (2 ^ i)) with hi|hi
    · rw [min_eq_left hi, mul_one]
      exact (hψ.anti le_rfl (one_le_pow₀ (by norm_num))).trans (le_max_right _ _)
    · rw [min_eq_right hi]
      exact le_mul_of_one_le_left (hψ.dyadic_pos i).le hm
  apply hdiv
  rw [← summable_nat_add_iff (L+1), ← summable_nat_add_iff 2]
  have hs' := (summable_nat_add_iff 2).mpr hs
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hψ.dyadic_pos _).le (sq_nonneg _))
    ?_ (hs'.mul_left (M * (100 * ((L : ℝ) + 1))))
  intro i
  rw [scaleMass_eq _ (by omega : 2 ≤ i+2), tolerance, dyadicTerm]
  have hd := density_anti (by omega : 2 ≤ i+2) (Nat.le_add_right (i+2) (L+1))
  have h₀ := density_pos (show 2 ≤ i+2+(L+1) by omega)
  refine (mul_le_mul_of_nonneg (h₁ _) (pow_le_pow_left₀ h₀.le hd 2)
    (hψ.dyadic_pos _).le (sq_nonneg _)).trans ?_
  exact le_of_eq (by field_simp)

end Gauge

end BeyondBox.BilliardLaw
