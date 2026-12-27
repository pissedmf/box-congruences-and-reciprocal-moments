module

public import BeyondBox.FibreFamily.TestData
public import BeyondBox.FibreFamily.Raw
public import Mathlib.Algebra.Polynomial.Lifts

/-!
# Clearing the original point and all the chosen nonvanishing tests
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K k σ : Type} [Field K] [Field k] {D W : Scale K} {A : Subfield K}
  {z s r : K} {m b d : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}

def numerator (f : σ → K[X]) (b : ℕ) (P : MvPolynomial σ ℤ) : K[X] :=
  ∑ e ∈ P.support, C ((Int.castRingHom K) (P.coeff e)) *
    (X^b)^(P.totalDegree - ∑ i ∈ e.support, e i) *
      ∏ i ∈ e.support, (f i)^(e i)

theorem numerator_evaluation (f : σ → K[X]) (b : ℕ) (P : MvPolynomial σ ℤ) (hz : z ≠ 0) :
    (numerator f b P).eval z / z^(b*P.totalDegree) =
      MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => (f i).eval z / z^b) P := by
  change _ = MvPolynomial.eval₂ _ _ P
  rw [numerator,eval_finsetSum,sum_div,MvPolynomial.eval₂_eq,pow_mul]
  apply sum_congr rfl
  intro e he
  have hl : (∑ i ∈ e.support, e i) ≤ P.totalDegree := MvPolynomial.le_totalDegree he
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_prod,div_pow,prod_div_distrib,
    prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ (pow_ne_zero b hz) hl]
  field_simp

theorem numerator_lifts (f : σ → K[X]) (b : ℕ) (P : MvPolynomial σ ℤ) (φ : k →+* K)
    (h : ∀ i, f i ∈ lifts φ) : numerator f b P ∈ lifts φ := by
  refine (lifts φ).sum_mem fun e _ => (lifts φ).mul_mem ((lifts φ).mul_mem ?_
    ((lifts φ).pow_mem (X_pow_mem_lifts φ b) _)) ?_
  · exact C'_mem_lifts ⟨(P.coeff e : k),by simp⟩
  exact (lifts φ).prod_mem fun i _ => (lifts φ).pow_mem (h i) _

theorem original_of_lifts {p : K[X]} (φ : k →+* K) (hc : ∀ x, Constant D A (φ x))
    (hp : p ∈ lifts φ) : Original D A p := by
  constructor
  intro i
  obtain ⟨x,hx⟩ := (lifts_iff_coeff_lifts p).mp hp i
  rw [← hx]
  exact hc x

theorem dilate_eval (p : K[X]) : (dilate s p).eval z = p.eval (s*z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,eval_add,eval_add,hp,hq]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,dilate_C,map_pow,dilate_X,
      eval_mul,eval_C,eval_pow,eval_mul,eval_C,eval_X,eval_mul,eval_C,eval_pow,eval_X]

theorem scaled_eval (R : Root D A r m) (p : K[X]) :
    (R.scaled b p).eval z / z^b = p.eval (R.parameter*z) / (R.parameter*z)^b := by
  rw [Root.scaled,eval_mul,eval_C,dilate_eval,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end BeyondBox.FibreFamily
