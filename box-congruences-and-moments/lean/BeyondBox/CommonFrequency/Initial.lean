module

public import BeyondBox.CommonFrequency.Integer
public import BeyondBox.CommonFrequency.Range

/-!
# The initial rectangle estimate from the common blacklist
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open Filter Real BeyondBox.MultiplierMoment

variable {q N a x y R : ℕ} [NeZero q]

theorem rectangle_small (hN : 1 ≤ N) (hq : suitable N q)
    (hL : 2*N ≤ lengthTest q)
    (hg : (q:ℝ)^(0.2:ℝ)*q*q^2*32 < (N:ℝ)^(4.97:ℝ))
    (ha : a < q) (hc : a.Coprime q) (hb : a ∉ blacklist q)
    (hx : x ≤ 2*N) (hy : y ≤ 2*N) (hr : minTest q ≤ R) (hr' : R ≤ maxTest q) :
    |window (row (Ioc 0 x) R a) y (0 : ZMod q) - (x:ℝ)/q*y| < (N:ℝ)^(1.99:ℝ)/q := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hw : (N:ℝ)^(0.99:ℝ) ≤ N := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hn (show (0.99:ℝ) ≤ 1 by norm_num)
  have hq' : (N:ℝ) ≤ 4*q := by
    have h := rpow_le_rpow_of_exponent_le hn (show (1:ℝ) ≤ 1.551 by norm_num)
    rw [rpow_one] at h
    linarith only [h,hq.1]
  have hrq : (N:ℝ)^(0.99:ℝ)/8 < q := by linarith
  have hrH : (N:ℝ)^(0.99:ℝ)/8 ≤ lengthTest q := by
    have h : 2*(N:ℝ) ≤ lengthTest q := by exact_mod_cast hL
    linarith
  have he : (x:ℝ)/q*((N:ℝ)^(0.99:ℝ)/8) ≤ (N:ℝ)^(1.99:ℝ)/q/2 := by
    have h' : (x:ℝ) ≤ 2*N := by exact_mod_cast hx
    rw [show (1.99:ℝ) = 1+0.99 by norm_num,rpow_add hn',rpow_one]
    field_simp
    nlinarith
  have hg' : (q:ℝ)*(q:ℝ)^(0.2:ℝ) <
      ((N:ℝ)^(0.99:ℝ)/8) * ((N:ℝ)^(1.99:ℝ)/q/2)^2 := by
    have he' : (N:ℝ)^(4.97:ℝ) = (N:ℝ)^(0.99:ℝ)*((N:ℝ)^(1.99:ℝ))^2 := by
      rw [show (4.97:ℝ) = 0.99+1.99*2 by norm_num,rpow_add hn',rpow_mul hn'.le,rpow_two]
    rw [he'] at hg
    field_simp
    linarith only [hg]
  have hpos : 0 < (N:ℝ)^(1.99:ℝ)/q := by positivity
  have hv : Choice.valid ⟨0,x,y,R⟩ (2*lengthTest q) (minTest q) (maxTest q) :=
    ⟨by change 0+x ≤ 2*lengthTest q; omega,by change y ≤ 2*lengthTest q; omega,hr,hr'⟩
  rw [blacklist,dite_eq_right (NeZero.ne q)] at hb
  have ht := discrepancy_test hv (hy.trans hL) ha hc hb (0 : ZMod q)
    (show (0:ℝ) ≤ (N:ℝ)^(0.99:ℝ)/8 by positivity) hrq hrH
    (show (x:ℝ)/q*((N:ℝ)^(0.99:ℝ)/8) < (N:ℝ)^(1.99:ℝ)/q by linarith)
    (hg'.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [he]) 2) (by positivity)))
  simpa only [zero_add] using ht

omit [NeZero q] in
theorem floor_error (hq : suitable N q) (hN : 1 ≤ N) (hx : x ≤ 2*N) (hy : y ≤ 2*N) :
    (x:ℝ)/q*y ≤ 16*(N:ℝ)^(0.89:ℝ) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  have hq' : (0:ℝ) < q := lt_of_lt_of_le (by positivity) hq.1
  have ha : (x:ℝ)*y ≤ 4*(N:ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul hx hy).trans_eq (show 2*N*(2*N)=4*N^2 by ring)
  have hl := rpow_le_rpow_of_exponent_le hn (show (2:ℝ) ≤ 0.89 + 1.551 by norm_num)
  rw [rpow_two,rpow_add hp] at hl
  rw [div_mul_eq_mul_div,div_le_iff₀ hq']
  linarith only [ha,hl,mul_le_mul_of_nonneg_left hq.1
    (show (0:ℝ) ≤ (N:ℝ)^(0.89:ℝ) by positivity)]

end BeyondBox.CommonFrequency
