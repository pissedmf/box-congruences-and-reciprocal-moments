module

public import BeyondBox.HyperTranslate.Products

/-!
# Second and first absolute moments on a pair of shells
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Targets (progression)
open HyperCompletion

variable {q Q H K X Y : ℕ} [NeZero Q]
variable {L : ℕ → ℝ} {E : ℕ → ℕ → ℝ} {a : ℤ}

def window (Q H X : ℕ) : ℝ := min (min H Q : ℕ) (2*(Q:ℝ)/X)

theorem window_nonneg (Q H X : ℕ) : 0 ≤ window Q H X := by unfold window; positivity

theorem window_le (Q H X : ℕ) : window Q H X ≤ (min H Q : ℕ) := min_le_left _ _

theorem weight_window (hx : 0 < X) (Q H : ℕ) : (X:ℝ) * window Q H X ≤ 2*Q := by
  rw [mul_comm, ← le_div_iff₀ (by positivity : (0:ℝ) < X)]
  exact min_le_right _ _

theorem weight_window_sq (hx : 0 < X) (Q H : ℕ) :
    (X:ℝ) * window Q H X ^ 2 ≤ 2*Q*(min H Q:ℕ) := by
  rw [sq, ← mul_assoc]
  exact mul_le_mul (weight_window hx Q H) (window_le Q H X)
    (window_nonneg _ _ _) (by positivity)

theorem progression_window {t : ZMod Q} (ht : t ∈ shell Q X) (hx : 0 < X) (H : ℕ) :
    ‖progression t H‖ ≤ window Q H X := by
  refine le_min (progression_le (mem_shell.mp ht).1 _) ?_
  rw [le_div_iff₀ (by positivity : (0:ℝ) < X), mul_comm]
  exact progression_shell ht H

def amplitude (a : ℤ) (H K : ℕ) (h k : ZMod Q) : ℂ :=
  progression h H * progression k H * C a K (h*k)

def squareBlock (a : ℤ) (Q H K X Y : ℕ) [NeZero Q] : ℝ :=
  ∑ h ∈ shell Q X, ∑ k ∈ shell Q Y, ‖amplitude a H K h k‖^2

theorem raw_squareBlock (hl : Subpower L) (h : ShortBound L E)
    (h1 : 1 < Q) (hQ : Q ≤ q) (ha : IsCoprime a (Q:ℤ)) (hk : 0 < K)
    (he : 0 ≤ E Q K) (hx : 0 < X) (hy : 0 < Y) (H : ℕ) :
    squareBlock a Q H K X Y ≤
      (window Q H X * window Q H Y)^2 *
        (16 * tauMax q * L q * ((X:ℝ)*Y*Q/K + E Q K)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (short_product hl h h1 hQ ha hk he X Y)
    (sq_nonneg _))
  unfold squareBlock
  simp only [mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rw [amplitude, norm_mul, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (progression_window hi hx H) (progression_window hj hy H)
      (norm_nonneg _) (window_nonneg _ _ _)) _) (sq_nonneg _)

theorem squareBlock_le (hl : Subpower L) (h : ShortBound L E)
    (h1 : 1 < Q) (hQ : Q ≤ q) (ha : IsCoprime a (Q:ℤ)) (hk : 0 < K)
    (he : 0 ≤ E Q K) (hx : 0 < X) (hy : 0 < Y) (H : ℕ) :
    squareBlock a Q H K X Y ≤ 16 * tauMax q * L q *
      ((2*Q*(min H Q:ℕ):ℝ)^2 * Q/K + ((min H Q:ℕ):ℝ)^4 * E Q K) := by
  have hq := h1.le.trans hQ
  have h₁ := subpower_tauMax.pos hq
  have h₂ := hl.pos hq
  have hp := window_nonneg Q H X
  have hr := window_nonneg Q H Y
  refine (raw_squareBlock hl h h1 hQ ha hk he hx hy H).trans ?_
  rw [mul_left_comm, mul_add ((window Q H X * window Q H Y)^2)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · have hv := mul_le_mul (weight_window_sq hx Q H) (weight_window_sq hy Q H)
      (by positivity) (by positivity)
    have hw := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv
      (Nat.cast_nonneg Q)) (Nat.cast_nonneg K)
    exact (by ring : (window Q H X * window Q H Y)^2 * ((X:ℝ)*Y*Q/K) =
      (X * window Q H X ^ 2) * (Y * window Q H Y ^ 2) * Q / K).trans_le
      (hw.trans_eq (by ring))
  · refine mul_le_mul_of_nonneg_right ?_ he
    have hv := mul_le_mul (window_le Q H X) (window_le Q H Y) hr (by positivity)
    exact (pow_le_pow_left₀ (by positivity) hv 2).trans_eq (by ring)

end BeyondBox.HyperTranslate
