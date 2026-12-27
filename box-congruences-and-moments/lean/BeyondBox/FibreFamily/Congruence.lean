module

public import BeyondBox.Size.Equation
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Comparing formal and truncated contacts modulo a prescribed power
-/

@[expose] public section

noncomputable section

open Polynomial BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K k : Type} [Field K] [Field k] {a b n m : ℕ}

namespace Precision

def modulus (K : Type) [Field K] (a : ℕ) : Ideal (PowerSeries K) :=
  Ideal.span {(PowerSeries.X : PowerSeries K)^a}

abbrev Target (K : Type) [Field K] (a : ℕ) := PowerSeries K ⧸ modulus K a

def series (K : Type) [Field K] (a : ℕ) : PowerSeries K →+* Target K a :=
  Ideal.Quotient.mk _

def poly (K : Type) [Field K] (a : ℕ) : K[X] →+* Target K a :=
  (series K a).comp Polynomial.coeToPowerSeries.ringHom

theorem series_zero (f : PowerSeries K) :
    series K a f = 0 ↔ PowerSeries.X^a ∣ f :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem poly_zero (f : K[X]) : poly K a f = 0 ↔ X^a ∣ f := by
  change series K a (f : PowerSeries K) = 0 ↔ _
  rw [series_zero,PowerSeries.X_pow_dvd_iff,Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_coe]

theorem poly_X : poly K a X = series K a PowerSeries.X := by
  rw [poly,RingHom.comp_apply,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X]

theorem cut (φ : k →+* K) (f : PowerSeries k) (h : a ≤ n) :
    poly K a ((PowerSeries.trunc n f).map φ) = series K a (PowerSeries.map φ f) := by
  change series K a ((((PowerSeries.trunc n f).map φ) : K[X]) : PowerSeries K) = _
  rw [← sub_eq_zero,← map_sub,series_zero,PowerSeries.X_pow_dvd_iff]
  intro i hi
  rw [map_sub,Polynomial.coeff_coe,coeff_map,PowerSeries.coeff_trunc,
    ite_eq_left (hi.trans_le h),PowerSeries.coeff_map,sub_self]

theorem retains (φ : k →+* K) {f : PowerSeries k} (h : PowerSeries.X^a ∣ f) (n : ℕ) :
    X^a ∣ (PowerSeries.trunc n f).map φ := by
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  rw [coeff_map,PowerSeries.coeff_trunc,PowerSeries.X_pow_dvd_iff.mp h _ hi,
    ite_self,map_zero]

theorem bound (φ : k →+* K) (f : PowerSeries k) :
    ((PowerSeries.trunc (n+1) f).map φ).natDegree ≤ n :=
  natDegree_map_le.trans (Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt f n))

theorem contact {L M : Type} [CommRing L] [CommRing M]
    {P : Plane L} {Q : Plane M} {f : Fin 2 → K[X]} {g : Fin 2 → PowerSeries K}
    {φ : L →+* K[X]} {ψ : M →+* PowerSeries K}
    (he : P.map ((poly K a).comp φ) = Q.map ((series K a).comp ψ))
    (h : ∀ i, poly K a (f i) = series K a (g i)) :
    X^a ∣ MvPolynomial.eval₂Hom φ f P ↔ PowerSeries.X^a ∣ MvPolynomial.eval₂Hom ψ g Q := by
  rw [← poly_zero,← series_zero,MvPolynomial.map_eval₂Hom,MvPolynomial.map_eval₂Hom,
    MvPolynomial.coe_eval₂Hom,MvPolynomial.coe_eval₂Hom,← MvPolynomial.eval_map,
    ← MvPolynomial.eval_map,he,funext h]

end Precision

end BeyondBox.FibreFamily
