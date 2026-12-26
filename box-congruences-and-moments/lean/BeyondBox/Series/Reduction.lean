module

public import BeyondBox.Series.Radius
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# An integral parameter with nonconstant reduction detects units
-/

@[expose] public section

noncomputable section

open Finset PowerSeries BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Series

variable {F : Type*} [Field F] {D : Scale F} {x y B : F⟦X⟧} {a b c q r : ℝ}

theorem detects (x : F⟦X⟧) (hx : x ≠ 0) (hz : constantCoeff x = 0)
    (P : Polynomial F) (hp : P ≠ 0) : Polynomial.aeval x P ≠ 0 := by
  obtain ⟨Q,hq,hn⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hp 0
  rw [map_zero,sub_zero] at hq hn
  rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero] at hn
  have he : constantCoeff (Polynomial.aeval x Q) = Q.eval 0 := by
    rw [Polynomial.aeval_def,Polynomial.hom_eval₂,hz]
    rw [show constantCoeff.comp (algebraMap F F⟦X⟧) = RingHom.id F from
      RingHom.ext fun _ => constantCoeff_C _]
    rfl
  have h : Polynomial.aeval x Q ≠ 0 := by
    intro h₀
    rw [h₀,map_zero] at he
    exact hn he.symm
  rw [hq,map_mul,map_pow,Polynomial.aeval_X]
  exact mul_ne_zero (pow_ne_zero _ hx) h

theorem commute {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (P : Polynomial A) (y : A⟦X⟧) :
    map φ (Polynomial.aeval y P) = Polynomial.aeval (map φ y) (P.map φ) :=
  Polynomial.map_aeval_eq_aeval_map (φ := φ) (ψ := map φ)
    (RingHom.ext fun _ => (map_C _ _).symm) P y

theorem survives (hx : High D x 0) (hz : constantCoeff x = 0)
    (hh : ∃ i, D.Exact (coeff i x) 0)
    (P : Polynomial F) (hp : ∀ i, D.high (P.coeff i) 0)
    (ha : ∃ j, D.Exact (P.coeff j) 0) :
    ∃ n, D.Exact (coeff n (Polynomial.aeval x P)) 0 := by
  let y := PowerSeries.mk fun i => D.inside (hx i)
  have he (n : ℕ) : D.ring.subtype (coeff n y) = coeff n x := by
    unfold y
    rw [coeff_mk]
    rfl
  have hy : map D.ring.subtype y = x := by ext n; rw [coeff_map,he]
  have hQ : P ∈ Polynomial.lifts D.ring.subtype :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun i => ⟨D.inside (hp i),rfl⟩
  obtain ⟨Q,hQ⟩ := (Polynomial.mem_lifts _).mp hQ
  have hy₀ : constantCoeff (map D.red y) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_map]
    have h : coeff 0 y = 0 := by
      apply D.ring.subtype_injective
      rw [he,coeff_zero_eq_constantCoeff,hz,map_zero]
    rw [h,map_zero]
  obtain ⟨i,hi⟩ := hh
  have hn : map D.red y ≠ 0 := by
    have h₁ : coeff i (map D.red y) ≠ 0 := by
      rw [coeff_map,D.unit_iff]
      rw [← he i] at hi
      exact hi
    exact fun h => h₁ (by rw [h,map_zero])
  obtain ⟨j,hj⟩ := ha
  have hm : Q.map D.red ≠ 0 := by
    have h₁ : (Q.map D.red).coeff j ≠ 0 := by
      rw [Polynomial.coeff_map,D.unit_iff]
      rw [← hQ,Polynomial.coeff_map] at hj
      exact hj
    exact fun h => h₁ (by rw [h,Polynomial.coeff_zero])
  have h := detects _ hn hy₀ _ hm
  rw [← commute] at h
  by_contra! hu
  apply h
  ext n
  rw [map_zero,coeff_map,← not_ne_iff,D.unit_iff]
  have ht := hu n
  rw [← hy,← hQ,← commute,coeff_map] at ht
  exact ht

end BeyondBox.Series
