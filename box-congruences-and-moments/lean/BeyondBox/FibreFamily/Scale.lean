module

public import BeyondBox.FibreFamily.Motion
public import BeyondBox.FibreFamily.Witness

/-!
# Rescaling polynomials before clearing the base root
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {r s : K} {m b : ℕ} {γ : ℝ} {R : Root D A r m} {p : K[X]}

/-- The substitution $T$ to $sT$ over the ambient field. -/
def dilate (s : K) : K[X] →+* K[X] := (aeval (C s * X) : K[X] →ₐ[K] K[X]).toRingHom

theorem dilate_C (x : K) : dilate s (C x) = C x :=
  aeval_C _ _

theorem dilate_X : dilate s X = C s * X := aeval_X _

theorem dilate_coeff (s : K) (p : K[X]) (i : ℕ) :
    (dilate s p).coeff i = p.coeff i * s ^ i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,coeff_add,coeff_add,hp,hq,add_mul]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,dilate_C,map_pow,dilate_X,mul_pow,
      ← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · rename_i h
      rw [h]
    rw [zero_mul]

theorem dilate_order (hs : s ≠ 0) :
    X^b ∣ dilate s p ↔ X^b ∣ p := by
  simp only [X_pow_dvd_iff,dilate_coeff,mul_eq_zero,pow_ne_zero _ hs,or_false]

theorem dilate_le (s : K) (p : K[X]) : (dilate s p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [dilate_coeff,coeff_eq_zero_of_natDegree_lt hi,zero_mul]

theorem unit_order (hs : s ≠ 0) : X^b ∣ C s * p ↔ X^b ∣ p := by
  simp only [X_pow_dvd_iff,coeff_C_mul,mul_eq_zero,hs,false_or]

namespace Root

variable (R : Root D A r m)

def parameter := r ^ R.den

theorem parameter_exact : D.Exact R.parameter (1/(m:ℝ)) :=
  R.slope ▸ R.value.pow R.den

theorem parameter_ground : R.parameter ∈ A := A.pow_mem R.ground _

theorem parameter_fixed {B : Derivation ℤ K K} (hr : B r = 0) : B R.parameter = 0 := by
  rw [parameter,Derivation.leibniz_pow,hr,smul_zero,smul_zero]

def scaled (b : ℕ) (p : K[X]) := C (R.parameter ^ b)⁻¹ * dilate R.parameter p

theorem coeff (p : K[X]) (b i : ℕ) :
    (R.scaled b p).coeff i =
      (R.parameter ^ b)⁻¹ * (p.coeff i * R.parameter^i) := by
  rw [scaled,coeff_C_mul,dilate_coeff]

theorem degree (p : K[X]) (b : ℕ) : (R.scaled b p).natDegree ≤ p.natDegree :=
  (natDegree_C_mul_le _ _).trans (dilate_le _ _)

theorem order {c : ℕ} : X^b ∣ R.scaled c p ↔ X^b ∣ p := by
  rw [scaled,unit_order (inv_ne_zero (pow_ne_zero _ R.parameter_exact.nz)),
    dilate_order R.parameter_exact.nz]

end Root

theorem Motion.substitution (M : Motion R γ) (p : K[X])
    (h : ∀ i, M.table.coeff i = r^min (i*R.den) M.cap * p.coeff i) :
    dilate R.parameter p = M.move := by
  ext i
  rw [dilate_coeff,Root.parameter,← pow_mul,mul_comm R.den,
    M.coeff,h,Motion.factor,← mul_assoc,← pow_add,mul_comm (p.coeff i)]
  congr 2
  omega

end BeyondBox.FibreFamily
