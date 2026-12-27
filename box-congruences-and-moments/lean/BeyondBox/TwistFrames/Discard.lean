module

public import BeyondBox.TwistFrames.Events
public import BeyondBox.TwistFrames.Growth
public import BeyondBox.TwistFrames.Table

/-!
# Short-range discarded rows for the quartic
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

open BeyondBox.TwistEuler

variable {n : ℕ} {A B : ℤ} {J : Finset (Fin (n+1))} (D : Colors A B J)

namespace Colors

variable (hd : 4*A^3+27*B^2 ≠ 0) (F : Dedekind D.r D.bad)
  {α η X C E M : ℝ} (G₀ : CensusData (D.labels hd F) α η X C E)
  (hη : 0 < η) (hm : Margins false α η X (X^(lossExp η))) (hP : PlanarAt A B η X)

theorem discarded (Z : Allowance A B η X M) :
    D.Events (D.rows hd F G₀ hη hm hP).discarded X (X^(heightExp α)) M := by
  let T := D.model hd F
  let W := D.rows hd F G₀ hη hm hP
  have hx := zero_lt_one.trans hm.xpos
  have hvec (y : D.Event) (hy : y ∈ W.discarded) :
      y.2.2 ∈ D.vectors y.1 η (T.dilation X y.1) := (W.mem_discarded.mp hy).2.2.1
  have hv (y) hy := (D.vector_mem _ _ _ _).mp (hvec y hy)
  have hp (y) hy := D.vector_positive _ _ _ (hvec y hy)
  refine ⟨fun y hy => (hv y hy).1.1, hp, ?_, ?_,
    fun y hy => (W.mem_discarded.mp hy).2.2.2, fun y hy => (hv y hy).2.2⟩
  · intro y hy
    have hU : T.dilation X y.1 ≤ Real.sqrt X :=
      (T.U_le hm.xpos hη (W.mem_discarded.mp hy).1).trans
        ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ hm.budget)).trans hm.windows)
    rw [← Int.cast_natCast, ← Int.eq_natAbs_of_nonneg (hp y hy).le]
    refine (hv y hy).1.2.2.1.trans ((pow_le_pow_left₀ (T.dilation_pos hx _).le hU 4).trans_eq ?_)
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt hx.le]
  · intro y hy
    have hU := (T.U_le hm.xpos hη (W.mem_discarded.mp hy).1).trans
      (Real.rpow_le_rpow_of_exponent_le hm.xpos.le
        (by unfold windowExp cutoffExp heightExp; linarith : windowExp α η ≤ heightExp α))
    refine (hv y hy).1.2.2.2.trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul Z.eta hU (T.dilation_pos hx _).le Z.pos.le

def short_data (Z : Allowance A B η X M) (hα : 0 < α) :
    (D.rows hd F G₀ hη hm hP).ShortData (X^(lossExp η)) := by
  have W := D.discarded hd F G₀ hη hm hP Z
  refine ⟨fun v => v.2.natAbs, fun v => (G A B v).natAbs,
    fun _ _ => Int.natAbs_mul _ _,
    fun y hy => factors_positive (W.positive y hy) (W.primitive y hy),
    fun y hy => growth Z hα (W.height y hy), ?_⟩
  intro q hq
  have hx := zero_lt_one.trans hm.xpos
  have hq' : 0 < q := by exact_mod_cast (Real.sqrt_nonneg _).trans_lt hq
  refine W.crowd Z (by positivity) hq' (filter_subset ..) ?_
  intro y hy
  rw [Q, Int.natAbs_mul]
  rcases (mem_filter.mp hy).2 with hl|hr
  · exact dvd_mul_of_dvd_left hl _
  · exact dvd_mul_of_dvd_right hr _

end Colors

end BeyondBox.TwistFrames
