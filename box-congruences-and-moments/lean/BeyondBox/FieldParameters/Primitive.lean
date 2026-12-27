module

public import BeyondBox.FieldParameters.Euler

/-!
# Primitive lattice points in one residue class
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open ArithmeticFunction
open scoped Moebius

variable {τ : Type*}

/-- The count in a class after imposing a further common divisor. -/
def multiples (s : Finset τ) (g : τ → ℕ) (h : ℕ) : ℝ :=
  ((s.filter fun x ↦ h ∣ g x).card : ℝ)

def primitive (s : Finset τ) (g : τ → ℕ) : ℝ :=
  ((s.filter fun x ↦ g x = 1).card : ℝ)

def summand (s : Finset τ) (g : τ → ℕ) (q h : ℕ) : ℝ :=
  if h.Coprime q then (μ h : ℝ) * multiples s g h else 0

theorem primitive_identity {s : Finset τ} {g : τ → ℕ} {q N : ℕ}
    (hc : ∀ x ∈ s, 0 < g x ∧ g x ≤ N ∧ (g x).Coprime q) :
    primitive s g = ∑ h ∈ cuts N, summand s g q h := by
  have hs (h : ℕ) : summand s g q h = ∑ x ∈ s, if h ∣ g x then (μ h : ℝ) else 0 := by
    unfold summand
    split
    · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, multiples]
    · rename_i hn
      symm
      apply sum_eq_zero
      intro x hx
      simp only [show ¬h ∣ g x from fun he ↦ hn ((hc x hx).2.2.of_dvd_left he), ↓reduceIte]
  simp_rw [hs]
  rw [sum_comm]
  have eq := sum_congr (s₁ := s) rfl fun x hx ↦ mobius_sum (hc x hx).1 (hc x hx).2.1
  rw [eq, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- Barroero--Widmer, Theorem 1.3, applied to the translated bounded
semialgebraic family and the lattice of step hq. The right side has
been weakened by q ≥ 1. This input concerns all points, including
nonprimitive ones. -/
def Davenport (s : Finset τ) (g : τ → ℕ) (q : ℕ) (P A D : ℝ) : Prop :=
  ∀ h ∈ cuts ⌊P⌋₊, h.Coprime q →
    |multiples s g h - (A / (q : ℝ)^2) / (h : ℝ)^2| ≤ D * (1 + P / h)

theorem discrepancy_sum {P D : ℝ} :
    (∑ h ∈ cuts ⌊P⌋₊, D * (1 + P / h)) = D * (⌊P⌋₊ + P * (harmonic ⌊P⌋₊ : ℝ)) := by
  simp only [cuts, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
    Nat.card_Icc, Nat.add_sub_cancel, div_eq_mul_inv, harmonic_eq_sum_Icc, Rat.cast_sum,
    Rat.cast_inv, Rat.cast_natCast]

theorem density_truncation {P A : ℝ} {q : ℕ} (hP : 1 ≤ P) (hq : 0 < q)
    (ha : 0 ≤ A) (hb : A ≤ 4 * P ^ 2) :
    |(A / (q : ℝ)^2) * density q - (A / (q : ℝ)^2) *
      ∑ h ∈ cuts ⌊P⌋₊, coefficient q h| ≤ 8 * P := by
  have hn : 1 ≤ ⌊P⌋₊ := Nat.floor_pos.mpr hP
  have hf : 1 ≤ (⌊P⌋₊ : ℝ) := by exact_mod_cast hn
  have hp : P ≤ 2 * (⌊P⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one P]
  have hv : 1 ≤ (q : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hq)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ A / (q : ℝ)^2)]
  refine (mul_le_mul ((div_le_self ha hv).trans hb) (tail_bound q _ hn)
    (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : (0:ℝ) < ⌊P⌋₊)]
  nlinarith

theorem primitive_discrepancy {s : Finset τ} {g : τ → ℕ} {q : ℕ} {P A D : ℝ}
    (hP : 1 ≤ P) (hq : 0 < q) (hd : 0 ≤ D)
    (ha : 0 ≤ A) (hb : A ≤ 4 * P ^ 2)
    (hc : ∀ x ∈ s, 0 < g x ∧ (g x : ℝ) ≤ P ∧ (g x).Coprime q)
    (hdav : Davenport s g q P A D) :
    |primitive s g - A / (q : ℝ)^2 * density q| ≤ (2 * D + 8) * P * (1 + Real.log P) := by
  have h0 := Real.log_nonneg hP
  let V := A / (q : ℝ)^2
  have hs (h : ℕ) (hh : h ∈ cuts ⌊P⌋₊) :
      |summand s g q h - V * coefficient q h| ≤ D * (1 + P / h) := by
    unfold summand coefficient
    split_ifs with hq'
    · rw [show V * ((μ h : ℝ) / (h : ℝ)^2) =
          (μ h : ℝ) * (V / (h : ℝ)^2) by ring, ← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mobius_abs _)).trans (hdav h hh hq')
    · rw [mul_zero, sub_zero, abs_zero]
      positivity
  rw [primitive_identity fun x hx ↦
    ⟨(hc x hx).1, Nat.le_floor (hc x hx).2.1, (hc x hx).2.2⟩]
  refine (abs_sub_le _ (V * ∑ h ∈ cuts ⌊P⌋₊, coefficient q h) _).trans ?_
  rw [abs_sub_comm (V * _)]
  refine (add_le_add (show |(∑ h ∈ cuts ⌊P⌋₊, summand s g q h) -
    V * ∑ h ∈ cuts ⌊P⌋₊, coefficient q h| ≤ ∑ h ∈ cuts ⌊P⌋₊, D * (1 + P / h) from ?_)
    (density_truncation hP hq ha hb)).trans ?_
  · rw [mul_sum, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hs)
  rw [discrepancy_sum]
  have hf := Nat.floor_le (show 0 ≤ P by linarith)
  have hh := harmonic_floor_le_one_add_log P hP
  have he := mul_le_mul_of_nonneg_left (add_le_add hf
    (mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ P))) hd
  have hl : 0 ≤ D * P * Real.log P := by positivity
  nlinarith [show 0 ≤ P * Real.log P by positivity]

end BeyondBox.FieldParameters
