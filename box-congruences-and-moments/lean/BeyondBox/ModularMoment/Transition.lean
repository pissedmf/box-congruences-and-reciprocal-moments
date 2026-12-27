module

public import BeyondBox.ModularMoment.Example
public import BeyondBox.ModularMoment.Interval

/-!
# The sharp twelfth moment at the first cubic transition
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.ModularMoment

open scoped Pointwise

variable {p N : ℕ} [Fact p.Prime] {C ε C₀ L : ℝ}

theorem cubic_factor (hc : 1 ≤ C) (hp : (p:ℝ) ≤ C*(N:ℝ)^2) :
    (N:ℝ) ≤ C * loss cubic N p := by
  have hq : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hC := zero_le_one.trans hc
  have hu : (N:ℝ)^3 / p ≤ loss cubic N p := by
    rw [loss, Fin.prod_univ_castSucc]
    exact (le_max_right _ _).trans
      (le_mul_of_one_le_left (by positivity) (one_le_loss quadratic N p))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hC)
  rw [← mul_div_assoc,le_div_iff₀ hq]
  exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans_eq (by ring)

/-- The cubic transition already saturates on the positive interval. -/
theorem cubic_necessary (hn : 0 < N) (hc : 1 ≤ C) (hp : (p:ℝ) ≤ C*(N:ℝ)^2) :
    (N:ℝ)^7 ≤ C * 7^3 * moment cubic (interval p N) (fun _ => 1) 6 := by
  have ht := interval_lower (p:=p) (s:=6) cubic hn (by rw [degree_three]; decide)
  rw [degree_three] at ht
  norm_num at ht
  have h₁ := mul_le_mul_of_nonneg_left (cubic_factor hc hp)
    (by positivity : (0:ℝ) ≤ (N:ℝ)^6)
  linarith only [h₁,mul_le_mul_of_nonneg_left ht (zero_le_one.trans hc)]

theorem cubic_upper (H : Estimate cubic (fun _ _ => True) ε C₀ L)
    (he : 0 < ε) (hL : 1 ≤ L) (hc : 1 ≤ C)
    (A : Finset (ZMod p)) (ha : A.Nonempty)
    (hd : ((A+A).card:ℝ) ≤ C₀*A.card) (hn : (A.card:ℝ)^2 ≤ C*p)
    (w : A → ℂ) :
    moment cubic (fun x : A => (x:ZMod p)) w 6 ≤
      L * C^3 * √C * (p:ℝ)^((1:ℝ)/2+ε) * twoNorm univ w ^ 12 := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hL' := zero_le_one.trans hL
  have hc' := zero_le_one.trans hc
  have hi : (A.card:ℝ) ≤ p :=
    Nat.cast_le.mpr ((card_le_univ _).trans_eq (ZMod.card _))
  have hu : (A.card:ℝ) ≤ √C * √(p:ℝ) := by
    rw [← Real.sqrt_mul hc']
    exact Real.le_sqrt_of_sq_le hn
  have ht := H p A ha hd trivial w 6
  rw [degree_three,Nat.sub_self,pow_zero,mul_one] at ht
  rw [show 12 = (2:ℕ)*6 by decide,pow_mul,twoNorm_sq,Real.rpow_add hp,← Real.sqrt_eq_rpow]
  have hx := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hi he.le) hL'
  have hy := (losses ha.card_pos hc hn).2.trans (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ C^3))
  have hz := mul_le_mul hx hy (zero_le_one.trans (one_le_loss _ _ _)) (by positivity)
  exact ht.trans ((mul_le_mul_of_nonneg_right hz
    (pow_nonneg (mass_nonneg _ _) 6)).trans_eq (by ring))

end BeyondBox.ModularMoment
