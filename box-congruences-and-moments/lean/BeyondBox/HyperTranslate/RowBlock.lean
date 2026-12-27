module

public import BeyondBox.HyperTranslate.Degree
public import BeyondBox.HyperTranslate.Inverse

/-!
# From the exact signed block to the inverse second moment
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN)
open Pairs.Targets (progression)
open HyperCompletion
open scoped ComplexConjugate

variable {q Q x U H K g X : ℕ} [NeZero Q] {a : ℤ}
  {L : ℕ → ℝ} {S : Finset (ℕ × ℕ)} {D : ℝ}

theorem full_sum (s : Finset ℕ) (z : ℕ → ℂ) :
    (∑ p ∈ s ×ˢ s, z p.1 * conj (z p.2)) = (‖∑ r ∈ s, z r‖:ℂ)^2 := by
  simp only [← Complex.mul_conj', map_sum, sum_product, sum_mul, mul_sum]
  exact sum_comm

theorem restricted_full (a : ℤ) (x U H K g Q X : ℕ) [NeZero Q] :
    restrictedBlock a x U H K g Q X (segmentN (K/g) ×ˢ segmentN (K/g)) =
    (rowBlock a x U H K g Q X : ℂ) := by
  rw [restrictedBlock, sum_div, rowBlock, Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [full_sum _ (fun r => inverseSum a x U g (k*(r:ZMod Q))), rowCoeff, dilates, norm_div,
    norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  push_cast
  ring

theorem restricted_real (hsym : ∀ p ∈ S, p.swap ∈ S)
    (a : ℤ) (x U H K g Q X : ℕ) [NeZero Q] :
    conj (restrictedBlock a x U H K g Q X S) = restrictedBlock a x U H K g Q X S := by
  unfold restrictedBlock
  rw [map_div₀, map_sum]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, Complex.conj_ofReal,
      signed_real hsym (fun r => inverseSum a x U g (k*(r:ZMod Q)))]
  · simp

theorem rowBlock_nonneg (a : ℤ) (x U H K g Q X : ℕ) [NeZero Q] :
    0 ≤ rowBlock a x U H K g Q X := sum_nonneg fun _ _ => sq_nonneg _

def blockPrice (a : ℤ) (x U H K g Q X : ℕ) [NeZero Q] :=
  (window Q H X)^2 / ((K:ℝ)^2*Q^2) *
    ∑ k ∈ shell Q X, ∑ r ∈ segmentN (K/g), ‖inverseSum a x U g (k*(r:ZMod Q))‖^2

theorem restricted_le (_hD : 0 ≤ D) (hd : degreeAtMost (K/g) S D)
    (a : ℤ) (x U H Q : ℕ) [NeZero Q] (hx : 0 < X) :
    ‖restrictedBlock a x U H K g Q X S‖ ≤ D * blockPrice a x U H K g Q X := by
  rw [restrictedBlock, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast, blockPrice, div_mul_eq_mul_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    mul_left_comm D]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (progression_window hk hx H) 2)
    (signed_degree hd (fun r => inverseSum a x U g (k*(r:ZMod Q))))
    (norm_nonneg _) (sq_nonneg _)

theorem rowBlock_le (a : ℤ) (x U H K g Q : ℕ) [NeZero Q] (hx : 0 < X) :
    rowBlock a x U H K g Q X ≤ ((K/g:ℕ):ℝ) * blockPrice a x U H K g Q X := by
  have hh := restricted_le (Nat.cast_nonneg _) (degree_full (K/g)) a x U H Q hx
  rw [restricted_full, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (rowBlock_nonneg _ _ _ _ _ _ _ _)] at hh
  exact hh

theorem blockPrice_raw (hl : Subpower L) (h : BoxBound L) (hq : 1 < Q)
    (hQ : Q ≤ q) (ha : IsCoprime a (Q:ℤ)) (hU : span x U g ≤ Q)
    (hm : K/g ≤ q) (H X : ℕ) :
    blockPrice a x U H K g Q X ≤
      (window Q H X)^2 / ((K:ℝ)^2*Q^2) *
        (tauMax q * (2 * ((span x U g:ℝ) * (spacingLoss L Q *
          (2*X*(K/g:ℕ) + 4*(span x U g:ℝ)))))) :=
  mul_le_mul_of_nonneg_left (inverse_product hl h hq hQ ha hU hm X) (by positivity)

end BeyondBox.HyperTranslate
