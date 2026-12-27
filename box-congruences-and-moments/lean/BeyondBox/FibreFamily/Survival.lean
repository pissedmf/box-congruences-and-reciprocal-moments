module

public import BeyondBox.FibreFamily.Clear

/-!
# Nonvanishing witnesses in the original table survive every motion
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D W : Scale K} {A : Subfield K}
  {z r : K} {m b d : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m} {t : ℝ}

abbrev Test := MvPolynomial (Fin 2 ⊕ Exponent) ℤ

def allowance (P : Test) (d : ℕ) := (d+1)*P.totalDegree

namespace Raw

variable (T : Raw R γ d b)

def input : Fin 2 ⊕ Exponent → K[X] :=
  Sum.elim (fun j => T.base j * X^(d*b))
    (fun e => (T.equation.coeff e : K[X]) * (X^b)^(e 0+e 1))

theorem input_eval (hz : z ≠ 0) (i : Fin 2 ⊕ Exponent) :
    (T.input i).eval (R.parameter*z) / (R.parameter*z)^((d+1)*b) =
      T.contact.before z i := by
  have hs := R.parameter_exact.nz
  cases i with
  | inl j =>
    change (T.base j * X^(d*b)).eval _ / _ = (R.scaled b (T.base j)).eval z / z^b
    rw [scaled_eval,eval_mul,eval_pow,eval_X,add_mul,one_mul,pow_add]
    field_simp
  | inr e =>
    change ((T.equation.coeff e : K[X]) * (X^b)^(e 0+e 1)).eval _ / _ =
      ((R.transform d b T.equation).coeff e : K[X]).eval z * (z^b)^(e 0+e 1) /
        z^((d+1)*b)
    rw [R.coefficient,eval_mul,eval_pow,eval_pow,eval_X,eval_mul,eval_C,dilate_eval,
      mul_pow,mul_pow,mul_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

def cleared (P : Test) := numerator T.input ((d+1)*b) P

theorem test_eval (P : Test) (hz : z ≠ 0) :
    MvPolynomial.eval₂Hom (Int.castRingHom K) (T.contact.before z) P =
      (R.scaled (allowance P d * b) (T.cleared P)).eval z / z^(allowance P d * b) := by
  rw [scaled_eval,cleared,show allowance P d * b = (d+1)*b*P.totalDegree by
    unfold allowance
    ring]
  rw [numerator_evaluation _ _ _ (mul_ne_zero R.parameter_exact.nz hz)]
  simp only [T.input_eval hz]

structure OverBase (T : Raw R γ d b) where
  k : Type
  [field : Field k]
  embed : k →+* K
  constant : ∀ x, Constant D A (embed x)
  base : ∀ j, T.base j ∈ lifts embed
  equation : ∀ e, (T.equation.coeff e : K[X]) ∈ lifts embed

theorem over (H : T.OverBase) (P : Test) : Original D A (T.cleared P) := by
  let := H.field
  apply original_of_lifts H.embed H.constant
  apply numerator_lifts
  intro i
  cases i with
  | inl j => exact (lifts H.embed).mul_mem (H.base j) (X_pow_mem_lifts _ _)
  | inr e =>
    exact (lifts H.embed).mul_mem (H.equation e) ((lifts H.embed).pow_mem (X_pow_mem_lifts _ _) _)

def passes (P : Test) : Prop := ¬ X^(allowance P d * b + b + 1) ∣ T.cleared P

theorem survives (H : T.OverBase) (P : Test) (hp : T.passes P)
    (Z : Depth D W A z t)
    (hs : ((allowance P d:ℝ)+1)*b*(1/m+t) < T.l*t) :
    ∃ u : ℝ, |u| ≤ ((allowance P d:ℝ)+1)*b*(1/m+t) ∧
      W.Exact (MvPolynomial.eval₂Hom (Int.castRingHom K) (T.contact.after z) P) u := by
  obtain ⟨a,ha,h⟩ := (T.over H P).witness R hp (allowance P d * b)
  have hl : (a:ℝ) ≤ ((allowance P d * b:ℕ):ℝ)+b := by exact_mod_cast ha
  have hu := Z.nonneg
  have hv : 0 ≤ 1/(m:ℝ)+t := by positivity
  let w := (a:ℝ) - ((allowance P d * b:ℕ):ℝ)
  have hw : w ≤ b := by dsimp only [w]; linarith
  refine ⟨w*(1/m+t),?_,T.contact.test T.control Z P h (T.test_eval P Z.parameter.nz) ?_⟩
  · rw [abs_mul,abs_of_nonneg hv]
    apply mul_le_mul_of_nonneg_right _ hv
    apply abs_le.mpr
    dsimp only [w]
    push_cast at *
    constructor <;> linarith [show (0:ℝ) ≤ (allowance P d)*b by positivity]
  have hw' := mul_le_mul_of_nonneg_right hw hv
  change w*(1/m+t) < T.l*t - _
  unfold allowance at hs
  push_cast at hs
  linarith

end Raw

end BeyondBox.FibreFamily
