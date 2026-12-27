module

public import BeyondBox.FibreFamily.FromFormal
public import BeyondBox.FibreFamily.Survival

/-!
# Explicit truncation precision for each fixed nonvanishing test
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K k σ : Type} [Field K] [Field k] {D : Scale K} {A : Subfield K}
  {r : K} {m b d a : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}

def homogenize {F : Type} [CommRing F] (x : F) (f : σ → F) (b : ℕ)
    (P : MvPolynomial σ ℤ) :=
  ∑ e ∈ P.support, ((P.coeff e:ℤ):F) * (x^b)^(P.totalDegree - ∑ i ∈ e.support, e i) *
    ∏ i ∈ e.support, (f i)^(e i)

theorem map_homogenize {F L : Type} [CommRing F] [CommRing L] (φ : F →+* L)
    (x : F) (f : σ → F) (b : ℕ) (P : MvPolynomial σ ℤ) :
    φ (homogenize x f b P) = homogenize (φ x) (φ ∘ f) b P := by
  simp only [homogenize,map_sum,map_mul,map_pow,map_intCast,map_prod,Function.comp_apply]

theorem as_homogenize (f : σ → K[X]) (b : ℕ) (P : MvPolynomial σ ℤ) :
    numerator f b P = homogenize X f b P := by
  have cast (z : ℤ) : Int.castRingHom K z = (z:K) := rfl
  simp only [numerator,homogenize,cast,map_intCast]

namespace Formal

open Precision

variable (T : Formal R γ d b k)

def over : T.raw.OverBase where
  k := k
  embed := T.embed
  constant := T.constant
  base j := (mem_lifts _).mpr ⟨_,rfl⟩
  equation e := by
    change (T.plane.coeff e : K[X]) ∈ lifts T.embed
    rw [T.coeff]
    exact (mem_lifts _).mpr ⟨_,rfl⟩

def inputs : Fin 2 ⊕ Exponent → PowerSeries K :=
  Sum.elim (fun j => PowerSeries.map T.embed (T.base j) * PowerSeries.X^(d*b))
    (fun e => PowerSeries.map T.embed (T.equation.coeff e) * (PowerSeries.X^b)^(e 0+e 1))

def passes (P : Test) : Prop := ¬ PowerSeries.X^(allowance P d * b + b + 1) ∣
  homogenize PowerSeries.X T.inputs ((d+1)*b) P

theorem input_eq (ha : a ≤ b+2*m+1) :
    poly K a ∘ T.raw.input = series K a ∘ T.inputs := by
  funext i
  cases i with
  | inl j =>
    change poly K a (T.basePart j * X^(d*b)) = series K a
      (PowerSeries.map T.embed (T.base j) * PowerSeries.X^(d*b))
    rw [map_mul,map_mul,map_pow,map_pow,poly_X,T.base_eq ha]
  | inr e =>
    change poly K a ((T.plane.coeff e : K[X]) * (X^b)^(e 0+e 1)) = series K a
      (PowerSeries.map T.embed (T.equation.coeff e) * (PowerSeries.X^b)^(e 0+e 1))
    simp only [map_mul,map_pow,poly_X,T.coeff_eq ha]

theorem passes_iff (P : Test) (h : allowance P d * b ≤ 2*m) :
    T.raw.passes P ↔ T.passes P := by
  have ha : allowance P d * b + b + 1 ≤ b+2*m+1 := by omega
  rw [Raw.passes,passes,Raw.cleared,as_homogenize,← poly_zero,← series_zero,
    map_homogenize,map_homogenize,poly_X,T.input_eq ha]

end Formal

end BeyondBox.FibreFamily
