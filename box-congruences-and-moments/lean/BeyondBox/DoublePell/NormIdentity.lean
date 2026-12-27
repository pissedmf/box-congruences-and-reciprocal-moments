module

public import BeyondBox.DoublePell.Field

/-!
# The exact norm-two factorization and the conjugate error
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {d : ℕ} {α : ℝ}

namespace NormPair

variable (p : NormPair d α) {z : ℤ√(d : ℤ)}

def num (w : ℤ√(d : ℤ)) : ℤ := 2*p.k*(w.re-p.D)*(w.re+p.D)

def den (e : ℤ√(d : ℤ)) : ℤ := 2*p.A*e.re*e.im

theorem norm_aux (hz : posEmb z * negEmb z = 1) :
    posEmb (p.w*z) * negEmb (p.w*z) = 2 * (p.D : ℝ)^2 := by
  rw [map_mul,map_mul,mul_mul_mul_comm,p.norm,hz,mul_one]

theorem rel_aux (z : ℤ√(d : ℤ)) :
    (p.A : ℝ)*α * posEmb (p.e*z)^2 = p.k * Real.sqrt d * posEmb (p.w*z)^2 := by
  rw [map_mul,map_mul,mul_pow,mul_pow,← mul_assoc,p.rel,mul_assoc]

theorem num_ne_zero (hz : posEmb z * negEmb z = 1) : p.num (p.w*z) ≠ 0 := by
  have h := p.norm_aux hz
  rw [emb_mul] at h
  push_cast at h
  have hd : (0:ℝ) < (p.D : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast p.dne)
  have hx : (p.D : ℝ)^2 < ((p.w*z).re : ℝ)^2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg ((p.w*z).im : ℝ))]
  have hx' : p.D^2 < (p.w*z).re^2 := by exact_mod_cast hx
  have h₁ : (p.w*z).re - p.D ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at hx'
    exact lt_irrefl _ hx'
  have h₂ : (p.w*z).re + p.D ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he,neg_sq] at hx'
    exact lt_irrefl _ hx'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) p.kne) h₁) h₂

theorem num_identity {w : ℤ√(d : ℤ)}
    (hw : posEmb w * negEmb w = 2 * (p.D : ℝ)^2) :
    2 * (p.num w : ℝ) = p.k * (posEmb w ^ 2 + negEmb w ^ 2) := by
  unfold num
  push_cast
  linear_combination
    -(p.k : ℝ)*(posEmb w + negEmb w + 2*w.re) * emb_add w + 2*(p.k : ℝ) * hw

theorem den_identity (e : ℤ√(d : ℤ)) :
    2 * Real.sqrt d * (p.den e : ℝ) = p.A * (posEmb e ^ 2 - negEmb e ^ 2) := by
  rw [sq_sub_sq,emb_add,emb_sub]
  unfold den
  push_cast
  ring

theorem error_identity {w e : ℤ√(d : ℤ)}
    (hw : posEmb w * negEmb w = 2 * (p.D : ℝ)^2)
    (he : (p.A : ℝ)*α * posEmb e^2 = p.k * Real.sqrt d * posEmb w^2) :
    2 * Real.sqrt d * ((p.num w : ℝ) - α*p.den e) =
      p.k * Real.sqrt d * negEmb w^2 + p.A * α * negEmb e^2 := by
  linear_combination Real.sqrt d * p.num_identity hw - α * p.den_identity e - he

/-- Along the unit orbit the signed discrepancy decays exactly as an inverse square. -/
theorem error_scaled (hd : 0 < d) (hz : posEmb z * negEmb z = 1) :
    |(p.num (p.w*z) : ℝ) - α*p.den (p.e*z)| * (posEmb z)^2 =
      |(p.num p.w : ℝ) - α*p.den p.e| := by
  rw [← abs_of_nonneg (sq_nonneg (posEmb z)),← abs_mul]
  apply congrArg abs
  apply mul_left_cancel₀ (show 2 * Real.sqrt d ≠ 0 by positivity)
  rw [← mul_assoc,p.error_identity (p.norm_aux hz) (p.rel_aux z),
      p.error_identity p.norm p.rel,map_mul,map_mul,mul_pow,mul_pow]
  have he : negEmb z^2 * posEmb z^2 = 1 := by rw [← mul_pow,mul_comm,hz,one_pow]
  linear_combination ((p.k : ℝ)*Real.sqrt d*negEmb p.w^2 + p.A*α*negEmb p.e^2)*he

end NormPair

end BeyondBox.DoublePell
