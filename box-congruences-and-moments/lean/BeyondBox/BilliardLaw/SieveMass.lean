module

public import BeyondBox.BilliardLaw.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.SmoothNumbers

/-!
# Squarefree reciprocal mass for an elementary upper-bound sieve
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def sieveMass (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, (μ n : ℝ) ^ 2 / n

private lemma sum_inv_sq (N : ℕ) : ∑ n ∈ Icc 1 N, 1 / (n : ℝ) ^ 2 ≤ 2 := by
  by_cases hN : N = 0
  · simp [hN]
  suffices ∑ n ∈ Icc 1 N, 1 / (n : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) by
    exact this.trans (sub_le_self _ (by positivity))
  induction N with
  | zero => contradiction
  | succ n ih =>
    by_cases hn : n = 0
    · norm_num [hn]
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hn' : (0 : ℝ) < n := by positivity
    refine (add_le_add_left (ih hn) _).trans ?_
    push_cast
    field_simp
    nlinarith

/-- A positive weighted cover, with multiplicities allowed. -/
theorem sum_le_cover {α β : Type*} [Nonempty β] {s : Finset α} {t : Finset β} {w : α → ℝ} {v : β → ℝ}
    (f : β → α) (hv : ∀ j ∈ t, 0 ≤ v j)
    (hc : ∀ i ∈ s, ∃ j ∈ t, f j = i ∧ w i ≤ v j) :
    ∑ i ∈ s, w i ≤ ∑ j ∈ t, v j := by
  choose! g h₁ h₂ h₃ using hc
  have hinj : Set.InjOn g (s : Set α) := by
    intro i hi j hj hij
    simpa only [h₂ i hi, h₂ j hj] using congrArg f hij
  have hsub : s.image g ⊆ t := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact h₁ i hi
  refine (sum_le_sum h₃).trans ?_
  rw [← sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hv j hj)

theorem sieveMass_nonneg (N : ℕ) : 0 ≤ sieveMass N := by
  unfold sieveMass
  exact sum_nonneg fun _ _ => by positivity

theorem harmonic_le_sieveMass (N : ℕ) : (harmonic N : ℝ) ≤ 2 * sieveMass N := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_inv_sq N) (sieveMass_nonneg N))
  unfold sieveMass
  rw [sum_mul_sum]
  rw [← sum_product']
  refine sum_le_cover (fun p : ℕ × ℕ => p.1 ^ 2 * p.2) (fun _ _ => by positivity) ?_
  intro n hn
  obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hn
  obtain ⟨a, b, ha, hb, hab, hs⟩ := Nat.sq_mul_squarefree_of_pos hn₀
  have ha' : a ≤ n := Nat.le_of_dvd hn₀ (hab ▸ dvd_mul_left _ _)
  have hb' : b ≤ n := Nat.le_of_dvd hn₀ (hab ▸ dvd_mul_of_dvd_left (dvd_pow_self b (by decide : 2 ≠ 0)) a)
  refine ⟨(b,a), mem_product.mpr ⟨mem_Icc.mpr ⟨hb, hb'.trans hn₁⟩,
    mem_Icc.mpr ⟨ha, ha'.trans hn₁⟩⟩, hab, ?_⟩
  have hμ : (μ a : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
  dsimp
  rw [← hab, hμ, Nat.cast_mul, Nat.cast_pow, mul_inv, one_div, one_div]

theorem log_le_sieveMass {z : ℝ} (hz : 0 ≤ z) : log z ≤ 2 * sieveMass ⌊z⌋₊ :=
  (log_le_harmonic_floor z hz).trans (harmonic_le_sieveMass _)

end BeyondBox.BilliardLaw
