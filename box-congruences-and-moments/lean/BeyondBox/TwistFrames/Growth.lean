module

public import BeyondBox.TwistFrames.Allowance

/-!
# Size and coprimality of the two discarded factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

variable {X η α M : ℝ} {A B : ℤ}

theorem H_nonneg (v : Vec) : 0 ≤ H v := (abs_nonneg _).trans (le_max_left _ _)

theorem G_bound (A B : ℤ) (v : Vec) :
    ((G A B v).natAbs:ℝ) ≤ coeff A B * H v^3 := by
  have hx : |(v.1:ℝ)| ≤ H v := le_max_left _ _
  have hy : |(v.2:ℝ)| ≤ H v := le_max_right _ _
  have hn := H_nonneg v
  have ha : |(v.1:ℝ)| * |(v.2:ℝ)|^2 ≤ H v^3 := by
    rw [show H v ^ 3 = H v * H v^2 by ring]
    exact mul_le_mul hx (pow_le_pow_left₀ (abs_nonneg _) hy 2) (sq_nonneg _) hn
  have hh : |(G A B v:ℝ)| ≤ coeff A B * H v^3 := by
    unfold G coeff
    push_cast
    refine (abs_add_le ..).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_pow,abs_mul,abs_mul,abs_pow,abs_mul,abs_pow]
    linarith [pow_le_pow_left₀ (abs_nonneg _) hx 3,
      mul_le_mul_of_nonneg_left ha (abs_nonneg (A:ℝ)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy 3) (abs_nonneg (B:ℝ))]
  simpa using hh

theorem factors_positive {v : Vec} (hq : 0 < Q A B v) (hv : VPrim v) :
    0 < v.2.natAbs ∧ 0 < (G A B v).natAbs ∧ v.2.natAbs.Coprime (G A B v).natAbs := by
  have hp : 0 < v.2.natAbs * (G A B v).natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natAbs_pos.mpr hq.ne'
  exact ⟨Nat.pos_of_mul_pos_right hp,Nat.pos_of_mul_pos_left hp,coprime_G A B hv⟩

theorem growth (Z : Allowance A B η X M) (hα : 0 < α) {v : Vec}
    (hv : H v ≤ M*X^(heightExp α)) :
    (v.2.natAbs:ℝ) ≤ (X^(lossExp η)*X^(3*heightExp α/2))^2 ∧
    ((G A B v).natAbs:ℝ) ≤ (X^(lossExp η)*X^(3*heightExp α/2))^2 := by
  have hx := zero_lt_one.trans Z.x
  have hm := Z.pos
  have hu : 1 ≤ X^(heightExp α) :=
    Real.one_le_rpow Z.x.le (by unfold heightExp; positivity)
  have h1 := one_le_mul_of_one_le_of_one_le Z.one hu
  have h2 : M*(M*X^(heightExp α))^3 ≤ (X^(lossExp η)*X^(3*heightExp α/2))^2 := by
    have he : (X^(3*heightExp α/2))^2 = (X^(heightExp α))^3 := by
      rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le]
      congr 1
      push_cast
      ring
    have hM : M^2 ≤ X^(lossExp η) :=
      (pow_le_pow_right₀ Z.one (by decide : 2 ≤ 6)).trans Z.cost
    rw [mul_pow _ _ 2,he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hM 2)
      (by positivity : 0 ≤ (X^(heightExp α))^3))
    exact le_of_eq (by ring)
  constructor
  · have hy : (v.2.natAbs:ℝ) ≤ H v := by simp [H]
    refine (hy.trans hv).trans (le_trans ?_ h2)
    exact (le_self_pow₀ h1 (by decide : 3 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) Z.one)
  · exact (G_bound A B v).trans ((mul_le_mul Z.size
      (pow_le_pow_left₀ (H_nonneg v) hv 3) (by have := H_nonneg v; positivity) hm.le).trans h2)

end BeyondBox.TwistFrames
