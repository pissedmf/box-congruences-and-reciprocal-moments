module

public import BeyondBox.Slicing.Select
public import BeyondBox.Slicing.Bound

/-!
# Quantitative control under two successive bounded projections
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.Slicing

open scoped Pointwise

variable {F : Type*} [AddCommGroup F] [DecidableEq F]
  {S T A : Finset F} {K H C : ℝ} {m : ℕ}

structure Envelope (A S : Finset F) (H C : ℝ) : Prop where
  nonempty : S.Nonempty
  positive : 1 ≤ H
  nonneg : 0 ≤ C
  card : (S.card : ℝ) ≤ H * A.card
  doubling : ((S+S).card : ℝ) ≤ C * S.card

theorem cost_one (m : ℕ) (hK : 0 ≤ K) : 1 ≤ cost K m := by
  unfold cost
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))

theorem extend (e : Envelope A S H C) (hm : m ≠ 0) :
    Envelope A (alphabet m S) (cost C m * H) (cost C (m+m)) := by
  have h₁ := cost_one m e.nonneg
  refine ⟨e.nonempty.mono (contains hm),one_le_mul_of_one_le_of_one_le h₁ e.positive,
    zero_le_one.trans (cost_one _ e.nonneg),?_,
    doubling e.nonempty e.nonneg e.doubling hm⟩
  rw [mul_assoc]
  exact (size e.nonempty e.nonneg e.doubling _).trans
    (mul_le_mul_of_nonneg_left e.card (zero_le_one.trans h₁))

theorem common (ha : A.Nonempty) (hK : 0 ≤ K) (hd : ((A+A).card : ℝ) ≤ K * A.card)
    {a b : ℕ} (ha' : a ≠ 0) (hb' : b ≠ 0) :
    Envelope A (alphabet b (alphabet a A))
      (cost (cost K (a+a)) b * cost K a) (cost (cost K (a+a)) (b+b)) := by
  exact extend ⟨ha.mono (contains ha'),cost_one _ hK,zero_le_one.trans (cost_one _ hK),
    size ha hK hd a,doubling ha hK hd ha'⟩ hb'

theorem envelope_power (e : Envelope A S H C) {Z p : ℝ} (h : (A.card : ℝ)^m ≤ Z * p) :
    (S.card : ℝ)^m ≤ (H^m * Z) * p := by
  refine (pow_le_pow_left₀ (by positivity) e.card m).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans e.positive) _)

end BeyondBox.Slicing
