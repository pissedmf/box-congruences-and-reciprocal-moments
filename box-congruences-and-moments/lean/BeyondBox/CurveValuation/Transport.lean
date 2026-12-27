module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.Ring
public import BeyondBox.CurveValuation.Regular
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

noncomputable section

section

/-!
# Transporting polynomial identities through a rational expression
-/

open Polynomial
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F R S M : Type} [Field F] [CommRing R] [CommRing S] [CommRing M]
    [Algebra F R] [Algebra F S] [Algebra F M]
    (f : M →ₐ[F] R) (g : M →ₐ[F] S) {x : R} {y : S} {A B : M}

theorem clear (hx : f B * x = f A) (hy : g B * y = g A) (p : F[X]) :
    ∃ n : ℕ, ∃ P : M, (f B)^n * aeval x p = f P ∧ (g B)^n * aeval y p = g P := by
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    refine ⟨n,algebraMap F M a * A^n,?_,?_⟩
    · rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,map_mul,
        f.commutes,map_pow,← hx,mul_pow]
      ring
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,map_mul,
      g.commutes,map_pow,← hy,mul_pow]
    ring
  | add p q hp hq =>
    obtain ⟨m,U,h₁,h₂⟩ := hp
    obtain ⟨n,V,h₃,h₄⟩ := hq
    refine ⟨m+n,U*B^n + V*B^m,?_,?_⟩
    · rw [map_add,map_add,map_mul,map_pow,map_mul,map_pow,← h₁,← h₃,pow_add]
      ring
    rw [map_add,map_add,map_mul,map_pow,map_mul,map_pow,← h₂,← h₄,pow_add]
    ring

theorem rational [IsDomain S] (hx : f B * x = f A) (hy : g B * y = g A)
    (hb : g B ≠ 0) (ht : ∀ Q, f Q = 0 → g Q = 0)
    (p : F[X]) (Q : M) (hp : aeval x p = f Q) : aeval y p = g Q := by
  obtain ⟨n,P,h₁,h₂⟩ := clear f g hx hy p
  have he := ht (B^n * Q - P) (by rw [map_sub,map_mul,map_pow,← hp,h₁,sub_self])
  rw [map_sub,map_mul,map_pow,sub_eq_zero] at he
  exact mul_left_cancel₀ (pow_ne_zero n hb) (h₂.trans he.symm)

end BeyondBox.CurveValuation

end

section

/-!
# Transporting all relations to a formal branch at a smooth point
-/

open PowerSeries
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F]

theorem atConstant {z : Fin 2 → F⟦X⟧} {x : Fin 2 → F} (hz : ∀ i, constantCoeff (z i) = x i)
    (P : Plane F) : constantCoeff (MvPolynomial.aeval z P) = MvPolynomial.eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C,MvPolynomial.eval_C]; exact constantCoeff_C _
  | add _ _ hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X _ _ hp => rw [map_mul,map_mul,MvPolynomial.aeval_X,hz,hp,map_mul,MvPolynomial.eval_X]

namespace Chart

theorem transport (T : Chart F) (p : Fin 2 → Polynomial F) (z : Fin 2 → F⟦X⟧)
    (hp : ∀ i, (p i).eval 0 = T.x i) (hd : 0 < (p 0).natDegree) (hf : value p T.H = 0)
    (hz : ∀ i, constantCoeff (z i) = T.x i) (hh : MvPolynomial.aeval z T.H = 0)
    (P : Plane F) (hP : value p P = 0) : MvPolynomial.aeval z P = 0 := by
  have hu : IsUnit (MvPolynomial.aeval z T.B) := by
    rw [isUnit_iff_constantCoeff,atConstant hz,isUnit_iff_ne_zero]
    exact T.unit
  have hv : X ∣ z 0 - algebraMap F F⟦X⟧ (T.x 0) :=
    X_dvd_iff.mpr (by rw [map_sub,hz]; exact sub_eq_zero.mpr (constantCoeff_C _).symm)
  have step (n : ℕ) (Q : Plane F) (hQ : value p Q = 0) : X^n ∣ MvPolynomial.aeval z Q := by
    induction n generalizing Q with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      have hq : MvPolynomial.eval T.x Q = 0 := by
        rw [← T.at_zero p hp,hQ,Polynomial.eval_zero]
      have he : value p (T.divide Q) = 0 := by
        have he := T.formula p hf hq
        change value p T.B * value p Q = (p 0 - Polynomial.C (T.x 0)) * value p (T.divide Q)
          at he
        rw [hQ,mul_zero,eq_comm,mul_eq_zero] at he
        exact he.resolve_left (T.horizontal_ne p hd)
      rw [← hu.dvd_mul_left,T.formula z hh hq,pow_succ']
      exact mul_dvd_mul hv (ih _ he)
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (step (n+1) _ hP) n (Nat.lt_succ_self _)

end Chart

end BeyondBox.CurveValuation

end
