module

public import BeyondBox.TwistExtended.Table

/-!
# Multiplicity and height of the discarded long-range rows
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistExtended

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

variable {A B : ℤ} (hd : 4*A^3+27*B^2 ≠ 0)
  (F : Dedekind (colors hd).r (colors hd).bad)
  {α η X C E : ℝ} (G₀ : CensusData ((colors hd).labels hd F) α η X C E)
  (hη : 0 < η) (hm : Margins true α η X (X^(lossExp η))) (hP : Sharp A B η X)

theorem long_data {M : ℝ} (Z : Allowance A B η X M) :
    (rows hd F G₀ hη hm hP).LongData (X^(lossExp η)) H (TwistLong.weight A B) := by
  let D := colors hd
  let T := D.model hd F
  let W := rows hd F G₀ hη hm hP
  have hx := zero_lt_one.trans hm.xpos
  have hvec (y : D.Event) (hy : y ∈ W.discarded) :
      y.2.2 ∈ D.vectors y.1 η (T.dilation X y.1) := (W.mem_discarded.mp hy).2.2.1
  have hv (y) hy := (D.vector_mem _ _ _ _).mp (hvec y hy)
  have hp (y) hy := D.vector_positive _ _ _ (hvec y hy)
  have hU (y) (hy : y ∈ W.discarded) : T.dilation X y.1 ≤ Real.sqrt X :=
    (T.U_le hm.xpos hη (W.mem_discarded.mp hy).1).trans
      ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ hm.budget)).trans hm.windows)
  have hw : D.Events W.discarded X (Real.sqrt X) M := by
    refine ⟨fun y hy => (hv y hy).1.1, hp, ?_, ?_,
      fun y hy => (W.mem_discarded.mp hy).2.2.2, fun y hy => (hv y hy).2.2⟩
    · intro y hy
      rw [← Int.cast_natCast, ← Int.eq_natAbs_of_nonneg (hp y hy).le]
      refine (hv y hy).1.2.2.1.trans
        ((pow_le_pow_left₀ (T.dilation_pos hx _).le (hU y hy) 4).trans_eq ?_)
      rw [show (4:ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt hx.le]
    · intro y hy
      refine (hv y hy).1.2.2.2.trans ?_
      rw [div_eq_inv_mul]
      exact mul_le_mul Z.eta (hU y hy) (T.dilation_pos hx _).le Z.pos.le
  refine ⟨fun y hy => ⟨H_nonneg _, (hv y hy).1.2.2.2⟩,
    fun y hy => TwistLong.weight_of_pos (hw.primitive y hy) (hp y hy), ?_⟩
  intro v
  have hM : M^2 ≤ X^(lossExp η) :=
    (pow_le_pow_right₀ Z.one (by decide : 2 ≤ 6)).trans Z.cost
  convert (hw.mult Z (Finset.Subset.refl _) v).trans hM using 2
  apply congrArg Finset.card
  ext y
  simp [W]

end BeyondBox.TwistExtended
