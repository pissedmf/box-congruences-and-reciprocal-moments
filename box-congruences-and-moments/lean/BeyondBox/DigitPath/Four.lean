module

public import BeyondBox.DigitPath.Frost

/-!
# Telescoping transition weights for a four-digit alphabet
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


namespace Law

def FourBound (A : Law) : Prop :=
  ∀ n d q : ℕ, 0 < q → d ≤ q → ∀ j ∈ Icc 1 4,
    (A.w n d q j:ℝ) ≤
      ((2*(q:ℝ)+d)/(2*((j:ℝ)*q+d)+q))^((2:ℝ)*0.78)

variable {A : Law} {v : Node}

theorem FourBound.telescopes (w : A.FourBound) (hB : ∀ n, A.B n = 4)
    (h : A.Legal v) :
    (v.mass:ℝ) ≤ (2 / (2*(v.p.den:ℝ)+v.p.last)) ^ ((2:ℝ)*0.78) := by
  induction h with
  | root => norm_num [root,start]
  | @step v h j hj ih =>
    have hj' := hj
    rw [kids,hB] at hj'
    have hu := w v.level _ _ h.sound.pos h.sound.last j hj'
    have hm : 0 ≤ (A.weight v j:ℝ) := by exact_mod_cast (h.weight_pos hj).le
    change ((v.mass * A.weight v j:ℚ):ℝ) ≤ _
    rw [Rat.cast_mul]
    refine (mul_le_mul ih hu hm (by positivity)).trans ?_
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have hp := h.sound.den_pos
    rw [div_mul_div_cancel₀ (by positivity : (2*(v.p.den:ℝ)+v.p.last) ≠ 0)]
    simp [child,Frame.advance]

private theorem elementary {q d x : ℝ} (hq : 0 < q) (hd : 0 ≤ d) (hm : d ≤ q)
    (hx : 0 < x) (h : q ≤ 5*x) :
    (2/(2*q+d)) ^ ((2:ℝ)*0.78) ≤
      50 * (x^2)^((1:ℝ)-0.78) * (1 / (q * (q+d))) := by
  have ha : (2/(2*q+d)) ^ ((2:ℝ)*0.78) ≤ (q^2)^(-(0.78:ℝ)) := by
    rw [Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),
      ← inv_pow,← Real.rpow_natCast_mul (by positivity),Nat.cast_ofNat]
    exact Real.rpow_le_rpow (by positivity) (by field_simp; linarith) (by norm_num)
  have hb : (q^2)^((1:ℝ)-0.78) ≤ 25 * (x^2)^((1:ℝ)-0.78) := by
    have hh : q^2 ≤ 25*x^2 := by nlinarith [sq_nonneg (q-5*x)]
    refine (Real.rpow_le_rpow (by positivity) hh (by norm_num : 0 ≤ (1:ℝ)-0.78)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 25) (by norm_num : (1:ℝ)-0.78 ≤ 1)).trans
        (Real.rpow_one _).le) (by positivity)
  apply ha.trans
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hc : (q^2)^(-(0.78:ℝ)) * q^2 = (q^2)^((1:ℝ)-0.78) := by
    rw [show (1:ℝ)-0.78 = -0.78+1 by ring,Real.rpow_add_one (by positivity)]
  have hq' : q*(q+d) ≤ 2*q^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hq' (by positivity :
    0 ≤ (q^2)^(-(0.78:ℝ)))]

theorem FourBound.density (w : A.FourBound) (hB : ∀ n, A.B n = 4) :
    A.Density 0.78 50 := by
  intro v h j hj
  have hv : (A.child v j).p.den ≤ 5*v.p.den := by
    have hj' := (mem_Icc.mp hj).2
    rw [hB] at hj'
    have hu := Nat.mul_le_mul_right v.p.den hj'
    change j*v.p.den + v.p.last ≤ 5*v.p.den
    have hm := h.sound.last
    omega
  apply (w.telescopes hB (h.step hj)).trans
  exact elementary (h.step hj).sound.den_pos (Nat.cast_nonneg _)
    (by exact_mod_cast (h.step hj).sound.last) h.sound.den_pos (by exact_mod_cast hv)

end Law

end BeyondBox.DigitPath
