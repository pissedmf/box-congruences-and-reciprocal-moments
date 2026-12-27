module

public import BeyondBox.FibreFamily.Values

/-!
# Recovering the unscaled equation from its finite numerator
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {z r : K} {m b d : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}

abbrev Exponent := Fin 2 →₀ ℕ

def shape (d : ℕ) : Finset Exponent :=
  ((range (d+1)) ×ˢ (range (d+1))).image fun a =>
    Finsupp.single 0 a.1 + Finsupp.single 1 a.2

theorem in_shape {e : Exponent} (he : e 0 + e 1 ≤ d) : e ∈ shape d := by
  refine mem_image.mpr ⟨(e 0,e 1),mem_product.mpr
    ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩,?_⟩
  ext i
  fin_cases i <;> simp

namespace Contact

variable (C : Contact R γ d b)

theorem support (H : Control C) : C.equation.support ⊆ shape d := by
  intro e he
  have hh := (MvPolynomial.le_totalDegree he).trans H.degree
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at hh
  exact in_shape hh

def scalar (z : K) (e : Exponent) : K :=
  (C.equation.coeff e : K[X]).eval z * (z^b)^(e 0+e 1) / z^((d+1)*b)

theorem scalar_fixed {B : Derivation ℤ K K} (hr : B r = 0) (hz : B z = 0)
    (e : Exponent) : B (C.scalar z e) = 0 := by
  rw [scalar,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz,
    evaluate _ hz,(C.equation.coeff e).property B hr,eval_zero]
  simp [Derivation.leibniz_pow,Derivation.leibniz_inv,hz]

theorem scalar_bound (H : Control C) (G : GaussField D A z) (e : Exponent) :
    D.high (C.scalar z e) (-(b*(1/(m:ℝ)))) := by
  have h₁ := (G.exact_z.pow b).pow (e 0 + e 1)
  have h₂ := (G.exact_z.pow ((d+1)*b)).inv
  have h₃ := eval_high G.high (H.coefficients e).high
  rw [scalar,div_eq_mul_inv]
  exact D.lower (D.mul (D.mul h₃ h₁.high) h₂.high) (by simp)

theorem formula (H : Control C) (hz : z ≠ 0) :
    C.value z = ∑ e ∈ shape d, C.scalar z e *
      (((C.cleared z).point 0)^(e 0) * ((C.cleared z).point 1)^(e 1)) := by
  let f (j : Fin 2) := (C.base j : K[X]) + X^b * (C.motion j).move
  have he (j) : (f j).eval z = z^b * (C.cleared z).point j := by
    change (f j).eval z = z^b * ((C.base j : K[X]).eval z / z^b + (C.motion j).move.eval z)
    dsimp only [f]
    rw [eval_add,eval_mul,eval_pow,eval_X,mul_add,
      mul_div_cancel₀ _ (pow_ne_zero b hz)]
  rw [← sum_subset (C.support H) (fun e _ he => by
    rw [scalar,MvPolynomial.notMem_support_iff.mp he]
    simp)]
  change (C.equation.eval₂ (fixed r).subtype f).eval z / z^((d+1)*b) = _
  rw [MvPolynomial.eval₂_eq',eval_finsetSum,sum_div]
  apply sum_congr rfl
  intro e _
  rw [Fin.prod_univ_two,eval_mul,eval_mul,eval_pow,eval_pow,he,he,
    scalar,pow_add,mul_pow,mul_pow]
  change (C.equation.coeff e : K[X]).eval z * _ / _ = _
  ring

end Contact

end BeyondBox.FibreFamily
