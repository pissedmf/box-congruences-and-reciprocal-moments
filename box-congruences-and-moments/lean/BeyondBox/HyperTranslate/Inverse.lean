module

public import BeyondBox.HyperTranslate.SpacingMass

/-!
# Second moment on a possibly multi-period interval of inverse phases
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN)
open Pairs.Targets (char progression addition)
open HyperCompletion
open scoped ComplexConjugate

variable {Q x U g T : ℕ} [NeZero Q] {a : ℤ} {L : ℕ → ℝ}

theorem inverseSum_neg (a : ℤ) (x U g : ℕ) (t : ZMod Q) :
    inverseSum a x U g (-t) = conj (inverseSum a x U g t) := by
  simp only [inverseSum, map_sum, ← char_neg, neg_mul]

theorem dilate_square_sum (a : ℤ) (x U g T : ℕ) :
    ((∑ t ∈ segmentN T, ‖inverseSum a x U g (t:ZMod Q)‖^2 : ℝ):ℂ) =
      ∑ w ∈ unitsIn Q x U g, ∑ v ∈ unitsIn Q x U g,
        progression ((inverse a v : ZMod Q) - inverse a w) T := by
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj',
    inverseSum, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  symm
  rw [sum_comm]
  symm
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  unfold progression
  refine sum_congr rfl fun t _ => ?_
  rw [← char_neg, ← addition]
  congr 1
  ring

/-- The interval can be longer than the modulus. This is needed when products
of a residue and a frequency cover many complete periods. -/
theorem inverse_second (hl : Subpower L) (h : BoxBound L) (hq : 1 < Q)
    (ha : IsCoprime a (Q:ℤ)) (hU : span x U g ≤ Q) (T : ℕ) :
    (∑ t ∈ segmentN T, ‖inverseSum a x U g (t:ZMod Q)‖^2) ≤
      (span x U g:ℝ) * (spacingLoss L Q * (T + 4*(span x U g:ℝ))) := by
  have hn : 0 ≤ ∑ t ∈ segmentN T, ‖inverseSum a x U g (t:ZMod Q)‖^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hp := (spacingLoss_subpower hl).pos hq.le
  rw [← abs_of_nonneg hn, ← Real.norm_eq_abs, ← Complex.norm_real,
    dilate_square_sum, ← mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  have hj (w : ℕ) (_hw : w ∈ unitsIn Q x U g) :
      ‖∑ v ∈ unitsIn Q x U g, progression ((inverse a v : ZMod Q) - inverse a w) T‖ ≤
      spacingLoss L Q * (T + 4*(span x U g:ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [one_mul] using spacing_mass hl h hq ha (isUnit_one : IsUnit (1:ZMod Q))
      (z:=inverse a w) (x:=x) (U:=U) (g:=g) (fun _ _ _ => hU) T
  rw [mul_assoc]
  exact (common_bound hj).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (unitsIn_card Q x U g)) (by positivity))

theorem inverse_signed (hl : Subpower L) (h : BoxBound L) (hq : 1 < Q)
    (ha : IsCoprime a (Q:ℤ)) (hU : span x U g ≤ Q) (T : ℕ) :
    signedSum (fun t : ZMod Q => ‖inverseSum a x U g t‖^2) T ≤
      2 * ((span x U g:ℝ) * (spacingLoss L Q * (T + 4*(span x U g:ℝ)))) := by
  simp only [signedSum, inverseSum_neg, RCLike.norm_conj, sum_add_distrib]
  rw [two_mul]
  exact add_le_add (inverse_second hl h hq ha hU T) (inverse_second hl h hq ha hU T)

theorem inverse_product {q : ℕ} (hl : Subpower L) (h : BoxBound L) (hq : 1 < Q)
    (hQ : Q ≤ q) (ha : IsCoprime a (Q:ℤ)) (hU : span x U g ≤ Q) {M : ℕ}
    (hm : M ≤ q) (X : ℕ) :
    (∑ k ∈ shell Q X, ∑ r ∈ segmentN M, ‖inverseSum a x U g (k*(r:ZMod Q))‖^2) ≤
      tauMax q * (2 * ((span x U g:ℝ) *
        (spacingLoss L Q * (2*X*M + 4*(span x U g:ℝ))))) := by
  have ht := subpower_tauMax.pos (hq.le.trans hQ)
  have hs := (spacingLoss_subpower hl).pos hq.le
  refine (shell_segment hQ hm X (fun t : ZMod Q => ‖inverseSum a x U g t‖^2)
    (fun _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ ht.le)
  refine (inverse_signed hl h hq ha hU _).trans ?_
  have hc : (cutoff Q X:ℝ) ≤ 2*X := by
    exact_mod_cast (show cutoff Q X ≤ 2*X from min_le_right _ _)
  rw [Nat.cast_mul]
  gcongr

end BeyondBox.HyperTranslate
