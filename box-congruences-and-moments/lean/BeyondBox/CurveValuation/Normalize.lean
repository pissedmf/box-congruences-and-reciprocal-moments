module

public import BeyondBox.CurveValuation.Coordinates
public import BeyondBox.CurveValuation.Transport
public import BeyondBox.Series.Parameter

@[expose] public section

noncomputable section

section

/-!
# Lifting a formal plane branch to a normalized polynomial parameter
-/

open PowerSeries
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F]

theorem origin {w : F⟦X⟧} (hw : constantCoeff w = 0) (p : Polynomial F) :
    constantCoeff (Polynomial.aeval w p) = p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add,map_add,hp,hq,Polynomial.eval_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C,map_mul,map_pow,hw,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]
    rw [show algebraMap F F⟦X⟧ = C from rfl,constantCoeff_C]

theorem first {w : F⟦X⟧} (hw : constantCoeff w = 0) (p : Polynomial F) :
    coeff 1 (Polynomial.aeval w p) = p.coeff 1 * coeff 1 w := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add,map_add,hp,hq,Polynomial.coeff_add,add_mul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C,coeff_one_mul,show algebraMap F F⟦X⟧ = C from rfl,coeff_C,
      constantCoeff_C,coeff_one_pow,hw,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
    rcases n with _|_|n
    · simp
    · simp [mul_comm]
    simp

theorem normalize [IsAlgClosed F] (T : Chart F) (z : Fin 2 → F⟦X⟧)
    (hz : ∀ i, constantCoeff (z i) = T.x i) (hf : MvPolynomial.aeval z T.H = 0)
    (h₁ : coeff 1 (z 0) ≠ 0)
    (p : Fin 2 → Polynomial F) (hp : 0 < (p 0).natDegree)
    (hx : ∀ i, (p i).eval 0 = T.x i) (he : Chart.value p T.H = 0) :
    ∃ (R : Fin 2 → Polynomial F) (w : F⟦X⟧), Nonempty (Series.Parameter R w) ∧
      (∀ i, Polynomial.aeval w (R i) = z i) ∧ (∀ i, (R i).natDegree ≤ (p i).natDegree) := by
  obtain ⟨u,hd,ho,hh,hu,A,B,hB,hA⟩ := coordinates T p hp hx he
  let f : Plane F →ₐ[F] Polynomial F := MvPolynomial.aeval u
  let g : Plane F →ₐ[F] F⟦X⟧ := MvPolynomial.aeval z
  have hb : constantCoeff (g B) ≠ 0 := (atConstant hz _).symm ▸ hB
  have hbu : IsUnit (g B) := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hb)
  obtain ⟨v,hv⟩ := (hbu.dvd : g B ∣ g A)
  have hv' : g B * v = g A := hv.symm
  have ha : MvPolynomial.eval T.x A = 0 := by
    rw [← T.at_zero u ho,← hA,Polynomial.eval_mul,Polynomial.eval_X,mul_zero]
  have hzv : constantCoeff v = 0 := by
    have h := congrArg constantCoeff hv'
    rw [map_mul,show constantCoeff (g A) = 0 from (atConstant hz _).trans ha] at h
    exact (mul_eq_zero.mp h).resolve_left hb
  have hcomp (i) : Polynomial.aeval v (u i) = z i := by
    have hi : Polynomial.aeval Polynomial.X (u i) = f (MvPolynomial.X i) := by
      unfold f
      rw [MvPolynomial.aeval_X,Polynomial.aeval_X_left_apply]
    have h := rational f g (x := Polynomial.X) hA hv' hbu.ne_zero
      (T.transport u z ho hd hh hz hf) _ _ hi
    exact h.trans (MvPolynomial.aeval_X _ _)
  let a := coeff 1 v
  have hn : a ≠ 0 := by
    rw [← hcomp,first hzv] at h₁
    exact right_ne_zero_of_mul h₁
  let w := C a⁻¹ * v
  let R := fun i => (u i).comp (Polynomial.C a * Polynomial.X)
  have hsub (i) : Polynomial.aeval w (R i) = z i := by
    unfold R w
    rw [Polynomial.aeval_comp,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,
      show algebraMap F F⟦X⟧ = C from rfl,← mul_assoc,← map_mul,mul_inv_cancel₀ hn,
      map_one,one_mul,hcomp]
  have hd' (i) : (R i).natDegree = (u i).natDegree := by
    unfold R
    rw [Polynomial.natDegree_comp,Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hn)
      Polynomial.X_ne_zero,Polynomial.natDegree_C,Polynomial.natDegree_X,zero_add,mul_one]
  refine ⟨R,w,⟨⟨?_,?_,MvPolynomial.C a⁻¹ * A,B,?_,?_,0,by rw [hd']; exact hd.ne'⟩⟩,
    hsub,fun i => (hd' i).trans_le (hu i)⟩
  · rw [show w = C a⁻¹ * v from rfl,map_mul,hzv,mul_zero]
  · unfold w
    rw [coeff_one_mul,hzv,mul_zero,zero_add,constantCoeff_C]
    exact mul_inv_cancel₀ hn
  · rw [show (fun i => Polynomial.aeval w (R i)) = z from funext hsub]
    exact hb
  rw [show (fun i => Polynomial.aeval w (R i)) = z from funext hsub,map_mul,
    MvPolynomial.aeval_C]
  change g B * (C a⁻¹ * v) = C a⁻¹ * g A
  rw [mul_left_comm,hv']

end BeyondBox.CurveValuation

end
