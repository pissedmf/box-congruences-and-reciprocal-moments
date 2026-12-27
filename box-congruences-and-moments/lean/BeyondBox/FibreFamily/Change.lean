module

public import BeyondBox.FibreFamily.Weighted
public import BeyondBox.FibreFamily.Fixed
public import BeyondBox.FibreFamily.Values

/-!
# The cleared transformation preserves contact and gradient orders
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {r : K} {m b d : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}

namespace Root

variable (R : Root D A r m)

def unit (b : ℕ) : fixed r := ⟨C (R.parameter^b),fixed_constant (by
  intro B h
  rw [Derivation.leibniz_pow,R.parameter_fixed h]
  simp)⟩

def inverse (b : ℕ) : fixed r := ⟨C (R.parameter^b)⁻¹,fixed_constant (by
  intro B h
  rw [Derivation.leibniz_inv,Derivation.leibniz_pow,R.parameter_fixed h]
  simp)⟩

def transform (d b : ℕ) (P : Plane (fixed r)) : Plane (fixed r) :=
  MvPolynomial.C (R.inverse ((d+1)*b)) * weighted (fixed_dilation R) (R.unit b) P

theorem evaluation (P : Plane (fixed r)) {f g : Fin 2 → K[X]}
    (h : ∀ j, C (R.parameter^b) * g j = dilate R.parameter (f j)) :
    MvPolynomial.eval₂Hom (fixed r).subtype g (R.transform d b P) =
      C (R.parameter^((d+1)*b))⁻¹ *
        dilate R.parameter (MvPolynomial.eval₂Hom (fixed r).subtype f P) := by
  rw [transform,map_mul,MvPolynomial.eval₂Hom_C,
    weighted.evaluate (fixed_dilation R) (R.unit b) _ (fixed r).subtype
      (dilate R.parameter) (fun _ => rfl) f g h]
  rfl

theorem transform_order {a : ℕ} (P : Plane (fixed r)) {f g : Fin 2 → K[X]}
    (h : ∀ j, C (R.parameter^b) * g j = dilate R.parameter (f j)) :
    X^a ∣ MvPolynomial.eval₂Hom (fixed r).subtype g (R.transform d b P) ↔
    X^a ∣ MvPolynomial.eval₂Hom (fixed r).subtype f P := by
  rw [R.evaluation _ h,unit_order (inv_ne_zero (pow_ne_zero _ R.parameter_exact.nz)),
    dilate_order R.parameter_exact.nz]

theorem gradient_order {a : ℕ} (P : Plane (fixed r)) (i : Fin 2)
    {f g : Fin 2 → K[X]}
    (h : ∀ j, C (R.parameter^b) * g j = dilate R.parameter (f j)) :
    X^a ∣ MvPolynomial.eval₂Hom (fixed r).subtype g (MvPolynomial.pderiv i (R.transform d b P)) ↔
    X^a ∣ MvPolynomial.eval₂Hom (fixed r).subtype f (MvPolynomial.pderiv i P) := by
  rw [transform,MvPolynomial.pderiv_C_mul,weighted.derivative,map_mul,
    MvPolynomial.eval₂Hom_C,map_mul,MvPolynomial.eval₂Hom_C,
    weighted.evaluate (fixed_dilation R) (R.unit b) _ (fixed r).subtype
      (dilate R.parameter) (fun _ => rfl) f g h]
  change X^a ∣ C (R.parameter^((d+1)*b))⁻¹ * (C (R.parameter^b) * _) ↔ _
  rw [unit_order (inv_ne_zero (pow_ne_zero _ R.parameter_exact.nz)),
    unit_order (pow_ne_zero _ R.parameter_exact.nz),dilate_order R.parameter_exact.nz]

theorem recovery (p : K[X]) :
    C (R.parameter^b) * R.scaled b p = dilate R.parameter p := by
  rw [scaled,← mul_assoc,← map_mul,mul_inv_cancel₀ (pow_ne_zero b R.parameter_exact.nz),
    map_one,one_mul]

theorem coefficient (P : Plane (fixed r)) (e : Fin 2 →₀ ℕ) :
    ((R.transform d b P).coeff e : K[X]) =
      C ((R.parameter^((d+1)*b))⁻¹ * (R.parameter^b)^(e 0+e 1)) *
        dilate R.parameter (P.coeff e) := by
  rw [transform,MvPolynomial.coeff_C_mul,weighted.coefficient]
  change C (R.parameter^((d+1)*b))⁻¹ * (dilate R.parameter (P.coeff e) *
    C (R.parameter^b)^(e 0+e 1)) = _
  simp only [map_mul,map_pow]
  ring

theorem coefficient_band (P : Plane (fixed r)) (e : Fin 2 →₀ ℕ)
    (hc : Original D A (P.coeff e : K[X]))
    (hp : X^((d-(e 0+e 1))*b) ∣ (P.coeff e : K[X]))
    (hd : (P.coeff e : K[X]).natDegree ≤ (d+1)*b + 2*m) :
    Band D A ((R.transform d b P).coeff e : K[X])
      (b*(1/(m:ℝ))) ((d+1)*b+2*m) := by
  rw [R.coefficient]
  constructor
  · intro i
    rw [coeff_C_mul,dilate_coeff]
    exact A.mul_mem (A.mul_mem (A.inv_mem (A.pow_mem R.parameter_ground _))
      (A.pow_mem (A.pow_mem R.parameter_ground _) _))
      (A.mul_mem (hc.coeff i).ground (A.pow_mem R.parameter_ground _))
  · intro i
    rw [coeff_C_mul,dilate_coeff]
    by_cases h : i < (d-(e 0+e 1))*b
    · rw [X_pow_dvd_iff.mp hp _ h,zero_mul,mul_zero]
      exact D.zero _
    have he : d*b ≤ (e 0+e 1)*b + i := by
      have hm := Nat.mul_le_mul_right b (show d ≤ e 0+e 1 + (d-(e 0+e 1)) by omega)
      rw [add_mul] at hm
      omega
    have ha : (d:ℝ)*b ≤ ((e 0+e 1:ℕ):ℝ)*b + i := by exact_mod_cast he
    apply D.lower (D.mul (D.mul (R.parameter_exact.pow ((d+1)*b)).reciprocal
      ((R.parameter_exact.pow b).pow (e 0+e 1)).high)
      (D.mul (hc.coeff i).high (R.parameter_exact.pow i).high))
    push_cast at ha ⊢
    linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ 1/(m:ℝ) by positivity)]
  exact (natDegree_C_mul_le _ _).trans ((dilate_le _ _).trans hd)

end Root

end BeyondBox.FibreFamily
