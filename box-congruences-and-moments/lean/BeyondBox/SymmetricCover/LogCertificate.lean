module

public import BeyondBox.SymmetricCover.Sparse

/-!
# A finite certificate for the Euler-product tail
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

def adjustedLog (p : Sparse) (ts : List Piece) (x : ℝ) :=
  Real.log (1 + p.value x) + Piece.total Piece.logTerm ts x

def adjustedDeriv (p : Sparse) (ts : List Piece) (x : ℝ) :=
  p.d x / (1 + p.value x) + Piece.total Piece.d ts x

/-- A certificate for cancellation to order 49. The last equality is an
identity of ordinary polynomials, after clearing the logarithmic denominator. -/
structure LogCertificate (p q : Sparse) (ts : List Piece) : Prop where
  degrees : ∀ t ∈ p, 8 ≤ t.1
  small : p.size ≤ 50
  bound : q.size ≤ 20000000
  positive : ∀ t ∈ ts, 0 < t.j
  cost : Piece.totalCost ts ≤ 500000
  algebra : ∀ x : ℝ, x * p.d x - (1 + p.value x) * Piece.total Piece.initial ts x =
    x ^ 50 * q.value x

namespace LogCertificate

variable {p q : Sparse} {ts : List Piece} {x : ℝ} (H : LogCertificate p q ts)
include H

theorem zero : adjustedLog p ts 0 = 0 := by
  have h := Sparse.bound H.degrees (x := 0) ⟨le_refl _, zero_le_one⟩
  have hp : p.value 0 = 0 := by simpa using h
  simp [adjustedLog, hp, Piece.total_zero H.positive]

theorem deriv (hx : x ∈ Icc (0 : ℝ) (1 / 5)) :
    HasDerivAt (adjustedLog p ts) (adjustedDeriv p ts x) x := by
  have hn : 1 + p.value x ≠ 0 := by linarith [Sparse.positive H.degrees H.small hx]
  exact (((Sparse.deriv p x).const_add 1).log hn).add (Piece.total_deriv H.positive hx)

theorem slope_bound (hx : x ∈ Icc (0 : ℝ) (1 / 5)) :
    |x * adjustedDeriv p ts x| ≤ 100000000 * x ^ 50 := by
  have hd := Sparse.positive H.degrees H.small hx
  have hp : 0 < 1 + p.value x := by linarith
  have hq := Sparse.bound (v := q) (m := 0) (x := x) (fun _ _ => Nat.zero_le _)
    ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hq' : |q.value x| ≤ 20000000 := by
    rw [pow_zero, mul_one] at hq
    exact hq.trans (by exact_mod_cast H.bound)
  have ht := Piece.total_remainder H.positive hx
  have h₁ : (Piece.totalCost ts : ℝ) ≤ 500000 := by exact_mod_cast H.cost
  have hn := pow_nonneg hx.1 50
  have he : x * adjustedDeriv p ts x =
      x ^ 50 * q.value x / (1 + p.value x) +
        (x * Piece.total Piece.d ts x + Piece.total Piece.initial ts x) := by
    rw [adjustedDeriv, ← H.algebra x]
    field_simp
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have h₂ : |x ^ 50 * q.value x / (1 + p.value x)| ≤ 40000000 * x ^ 50 := by
    rw [abs_div, abs_mul, abs_of_nonneg hn, abs_of_pos hp, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hq' hn, mul_le_mul_of_nonneg_left hd hn]
  linarith [mul_le_mul_of_nonneg_right h₁ hn]

theorem log_bound (hx : x ∈ Icc (0 : ℝ) (1 / 5)) :
    |adjustedLog p ts x| ≤ 100000000 * x ^ 50 := by
  rcases hx.1.eq_or_lt with rfl | hx'
  · simp [H.zero]
  have h₁ : ContinuousOn (adjustedLog p ts) (Icc 0 x) := by
    intro y hy
    exact (H.deriv ⟨hy.1, hy.2.trans hx.2⟩).continuousAt.continuousWithinAt
  have h₂ : ∀ y ∈ Ioo 0 x, HasDerivAt (adjustedLog p ts) (adjustedDeriv p ts y) y :=
    fun _ hy => H.deriv ⟨hy.1.le, hy.2.le.trans hx.2⟩
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope _ _ hx' h₁ h₂
  have hb := H.slope_bound (x := c) ⟨hc.1.le, hc.2.le.trans hx.2⟩
  rw [abs_mul, abs_of_pos hc.1, he, H.zero, sub_zero, sub_zero, abs_div, abs_of_pos hx'] at hb
  have h₃ : |adjustedLog p ts x| / x ≤ 100000000 * c ^ 49 := by
    apply le_of_mul_le_mul_left _ hc.1
    convert hb using 1
    ring
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.1.le hc.2.le 49)
    (by norm_num))
  rw [div_le_iff₀ hx'] at h₄
  convert h₄ using 1
  ring

end LogCertificate

end BeyondBox.SymmetricCover
