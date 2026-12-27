module

public import BeyondBox.HyperTranslate.Domination

/-!
# Prime, composite, and conditional error terms for the second moment
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.HyperTranslate

open HyperCompletion

variable {q Q H K : ℕ} [NeZero Q] {a : ℤ} {L : ℕ → ℝ}

theorem axis_prime (hp : Nat.Prime Q) (a : ℤ) (hk : 0 < K)
    (hK : K < Q) (hH : H ≤ Q) :
    spectral a Q H K 2 ≤ 3 * ((Q:ℝ)^2 * ((H:ℝ)^2*Q/K)) + innerMass a Q H K 2 := by
  rw [spectral_split, C_zero_prime hp a hk hK, norm_neg, norm_one, one_pow]
  have he := (progression_energy Q H).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (min_le_right H Q)) (Nat.cast_nonneg _))
  have hm := mul_le_mul_of_nonneg_left he (sq_nonneg (H:ℝ))
  have hn := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg H) (Nat.cast_le.mpr hH : (H:ℝ) ≤ Q) 2)
    (sq_nonneg (H:ℝ))
  have ht : (H:ℝ)^2 ≤ (H:ℝ)^2 * Q/K :=
    (le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hK.le) (sq_nonneg _))
  norm_num only [mul_one]
  linarith only [hm, hn, mul_le_mul_of_nonneg_left ht (sq_nonneg (Q:ℝ))]

omit [NeZero Q] in
theorem errorBH_price (H K : ℕ) (V : ℝ)
    (hv : ((min H Q:ℕ):ℝ)^4 ≤ Q*V) :
    ((min H Q:ℕ):ℝ)^4 * errorBH Q K ≤
      (Q:ℝ)^2 * (V + (H:ℝ)^4/K^2) := by
  have ht := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) Q)
  have hg := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (min_le_left H Q) : ((min H Q:ℕ):ℝ) ≤ H) 4)
      (show 0 ≤ (Q:ℝ)^2 / K^2 by positivity)
  unfold errorBH
  simp only [div_eq_mul_inv] at hg ⊢
  linarith only [ht, hg]

theorem conditional_spectral (hl : Subpower L) (h : ShortBound L errorBH)
    (h1 : 1 < Q) (hQ : Q ≤ q) (ha : IsCoprime a (Q:ℤ)) (hk : 0 < K)
    (hK : K ≤ q) (H : ℕ) (V : ℝ)
    (hv : ((min H Q:ℕ):ℝ)^4 ≤ Q*V) (hv' : 0 ≤ V) :
    spectral a Q H K 2 ≤ loss L q *
      ((Q:ℝ)^2 * ((H:ℝ)^2*q/K + (V + (H:ℝ)^4/K^2))) := by
  refine combine_second hl h1 hQ a hk hK H (by unfold axisPrice; linarith) (Or.inl ?_)
  exact inner_short_common hl h h1 hQ ha hk (by unfold errorBH; positivity)
    H (errorBH_price H K V hv)

theorem common_cube (Q H : ℕ) :
    ((min H Q:ℕ):ℝ)^4 ≤ Q*(H:ℝ)^3 := by
  rw [pow_succ']
  exact mul_le_mul (Nat.cast_le.mpr (min_le_right _ _))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (min_le_left _ _)) _)
      (by positivity) (by positivity)

theorem either_error (Q : ℕ) (hh : 0 < H) :
    (H:ℝ)^2 * Q ≤ (H:ℝ)^(10/3:ℝ) ∨
    ((min H Q:ℕ):ℝ)^4 * errorWeil Q K ≤ (Q:ℝ)^2 * (H:ℝ)^(10/3:ℝ) := by
  have hp : (0:ℝ) < H := by exact_mod_cast hh
  let t := (H:ℝ)^(2/3:ℝ)
  have h₁ : (H:ℝ)^2 * t^2 = (H:ℝ)^(10/3:ℝ) := by
    unfold t
    rw [← rpow_mul_natCast hp.le, ← rpow_natCast (H:ℝ) 2, ← rpow_add hp]
    norm_num
  have h₂ : (H:ℝ)^(10/3:ℝ) * t = (H:ℝ)^4 := by
    unfold t
    rw [← rpow_add hp, show 10/3 + 2/3 = (4:ℝ) by norm_num, rpow_ofNat]
  rcases le_total (Q:ℝ) (t^2) with hu|hv
  · exact Or.inl ((mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq h₁)
  right
  have h3 := (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (min_le_left H Q) : ((min H Q:ℕ):ℝ) ≤ H) 4)
  have h4 := h3.trans (h₂.symm.trans_le (mul_le_mul_of_nonneg_left
    (le_sqrt (by unfold t; positivity) (by positivity) |>.mpr hv) (by positivity)))
  refine (mul_le_mul_of_nonneg_right h4 (show 0 ≤ errorWeil Q K
    by unfold errorWeil; positivity)).trans_eq ?_
  unfold errorWeil
  linear_combination (Q:ℝ)*(H:ℝ)^(10/3:ℝ) * sq_sqrt (Nat.cast_nonneg Q)

theorem unconditional_spectral (hl : Subpower L) (h : ShortBound L errorWeil)
    (hw : PointBound) (h1 : 1 < Q) (hQ : Q ≤ q) (ha : IsCoprime a (Q:ℤ)) (hk : 0 < K)
    (hK : K ≤ q) (hh : 0 < H) :
    spectral a Q H K 2 ≤ loss L q *
      ((Q:ℝ)^2 * (axisPrice q H K + (H:ℝ)^(10/3:ℝ))) := by
  have hq := h1.le.trans hQ
  have ht := subpower_tauMax.pos hq
  have hb := subpower_budget.envelope.pos hq
  have hs := hl.pos hq
  refine combine_second hl h1 hQ a hk hK H (le_add_of_nonneg_right (by positivity)) ?_
  rcases either_error (K:=K) Q hh with hsmall|hlarge
  · right
    refine (inner_weil_common hw h1 hQ a hk H).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hsmall.trans (le_add_of_nonneg_left (by unfold axisPrice; positivity)))
        (sq_nonneg _)) (by positivity)
  · left
    refine (inner_short_common hl h h1 hQ ha hk (by unfold errorWeil; positivity)
      H hlarge).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl) (sq_nonneg _)) (by positivity)

theorem prime_weil (hl : Subpower L) (h : ShortBound L errorWeil)
    (hp : Nat.Prime Q) (ha : IsCoprime a (Q:ℤ)) (hk : 0 < K)
    (hK : K < Q) (hH : H ≤ Q) :
    spectral a Q H K 2 ≤ (3 + loss L Q) *
      ((Q:ℝ)^2 * ((H:ℝ)^2*Q/K + (H:ℝ)^4/√Q)) := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hp.pos
  have hv : ((min H Q:ℕ):ℝ)^4 * errorWeil Q K ≤ (Q:ℝ)^2 * ((H:ℝ)^4/√Q) := by
    rw [min_eq_left hH, errorWeil, ← mul_div_assoc, le_div_iff₀ (sqrt_pos.mpr hq)]
    exact le_of_eq (by linear_combination (H:ℝ)^4 * Q * sq_sqrt hq.le)
  have hs := inner_short_common hl h hp.one_lt le_rfl ha hk
    (by unfold errorWeil; positivity) H hv
  have hd : 64 * envelope budget Q ^ 2 * tauMax Q * L Q ≤ loss L Q := by
    unfold loss
    linarith only [sq_nonneg (tauMax Q), sq_nonneg (tauMax Q ^ 2)]
  have hu := mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (Q:ℝ)^2 * ((H:ℝ)^2*Q/K + (H:ℝ)^4/√Q) by positivity)
  have hm : 0 ≤ (Q:ℝ)^2 * ((H:ℝ)^4/√Q) := by positivity
  linarith only [hs, hu, hm, axis_prime hp a hk hK hH]

end BeyondBox.HyperTranslate
