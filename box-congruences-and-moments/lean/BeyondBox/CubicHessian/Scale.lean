module

public import BeyondBox.CubicHessian.Gradient

/-!
# Weight one of the implicit Hessian
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicHessian

open SquareAlgebra Icosahedron

section Ring
variable {K : Type*} [CommRing K]

theorem scale_Rd (a d u v : K) :
    Rd (a*d) (a*u) (a^3*v) = a^8*Rd d u v := by
  unfold Rd
  ring

theorem scale_Ru (a d u v : K) :
    Ru (a*d) (a*u) (a^3*v) = a^8*Ru d u v := by
  unfold Ru
  ring

theorem scale_Rv (a d u v : K) :
    Rv (a*d) (a*u) (a^3*v) = a^6*Rv d u v := by
  unfold Rv R₁ R₂
  ring

theorem scale_Rdd (a d u v : K) :
    Rdd (a*d) (a*u) (a^3*v) = a^7*Rdd d u v := by
  unfold Rdd
  ring

theorem scale_Rdu (a d u v : K) :
    Rdu (a*d) (a*u) (a^3*v) = a^7*Rdu d u v := by
  unfold Rdu
  ring

theorem scale_Ruu (a d u v : K) :
    Ruu (a*d) (a*u) (a^3*v) = a^7*Ruu d u v := by
  unfold Ruu
  ring

theorem scale_Rdv (a d u v : K) :
    Rdv (a*d) (a*u) (a^3*v) = a^5*Rdv d u v := by
  unfold Rdv
  ring

theorem scale_Ruv (a d u v : K) :
    Ruv (a*d) (a*u) (a^3*v) = a^5*Ruv d u v := by
  unfold Ruv
  ring

theorem scale_Rvv (a d u v : K) :
    Rvv (a*d) (a*u) (a^3*v) = a^3*Rvv d u v := by
  unfold Rvv
  ring

end Ring

variable {K : Type*} [Field K]

theorem scale_gradient {a : K} (ha : a ≠ 0) (d u v : K) :
    gradient (a*d) (a*u) (a^3*v) = a^2 • gradient d u v := by
  simp only [gradient,scale_Rd,scale_Ru,scale_Rv]
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv,
    mul_inv_rev] <;> field_simp

private theorem scale_entry {a : K} (ha : a ≠ 0) (A B C W X Y H : K) :
    entry (a^7*A) (a^5*B) (a^5*C) (a^3*W) (a^2*X) (a^2*Y) (a^6*H) =
      a * entry A B C W X Y H := by
  simp only [entry,div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem scale_hessian {a : K} (ha : a ≠ 0) (d u v : K) :
    hessian (a*d) (a*u) (a^3*v) = a • hessian d u v := by
  simp only [hessian, scale_gradient ha, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    scale_Rv, scale_Rdd, scale_Rdu, scale_Ruu, scale_Rdv, scale_Ruv, scale_Rvv, scale_entry ha]
  rfl

theorem scale_det (a : K) (H : K × K × K) : det (a • H) = a^2 * det H := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

end BeyondBox.CubicHessian
