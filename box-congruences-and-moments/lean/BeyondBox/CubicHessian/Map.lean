module

public import BeyondBox.CubicHessian.Numerator

/-!
# Functoriality of the certificate under specialization
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicHessian

open Icosahedron SquareAlgebra

variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)

def mapVec (x : A × A × A) : B × B × B := (φ x.1, φ x.2.1, φ x.2.2)

def mapFrac (x : Fraction A) : Fraction B := ⟨φ x.den, mapVec φ x.num⟩

theorem map_diff (x y : Fraction A) :
    mapFrac φ (diff x y) = diff (mapFrac φ x) (mapFrac φ y) := by
  simp [mapFrac, mapVec, diff, smul_eq_mul]

private theorem map_Rd (d u v : A) : φ (Rd d u v) = Rd (φ d) (φ u) (φ v) := by
  simp [Rd,map_ofNat]

private theorem map_Ru (d u v : A) : φ (Ru d u v) = Ru (φ d) (φ u) (φ v) := by
  simp [Ru,map_ofNat]

private theorem map_Rv (d u v : A) : φ (Rv d u v) = Rv (φ d) (φ u) (φ v) := by
  simp [Rv, R₁, R₂,map_ofNat]

private theorem map_Rdd (d u v : A) : φ (Rdd d u v) = Rdd (φ d) (φ u) (φ v) := by
  simp [Rdd,map_ofNat]

private theorem map_Rdu (d u v : A) : φ (Rdu d u v) = Rdu (φ d) (φ u) (φ v) := by
  simp [Rdu,map_ofNat]

private theorem map_Ruu (d u v : A) : φ (Ruu d u v) = Ruu (φ d) (φ u) (φ v) := by
  simp [Ruu,map_ofNat]

private theorem map_Rdv (d u v : A) : φ (Rdv d u v) = Rdv (φ d) (φ u) (φ v) := by
  simp [Rdv,map_ofNat]

private theorem map_Ruv (d u v : A) : φ (Ruv d u v) = Ruv (φ d) (φ u) (φ v) := by
  simp [Ruv,map_ofNat]

private theorem map_Rvv (d u v : A) : φ (Rvv d u v) = Rvv (φ d) (φ u) (φ v) := by
  simp [Rvv,map_ofNat]

theorem map_sheet (d u v : A) : mapFrac φ (sheet d u v) = sheet (φ d) (φ u) (φ v) := by
  simp only [sheet,mapFrac,mapVec,numerator,map_pow,map_neg,map_sub,map_add,map_mul,map_Rd,
    map_Ru,map_Rv,map_Rdd,map_Rdu,map_Ruu,map_Rdv,map_Ruv,map_Rvv]

theorem map_combine (d u v : Fin 4 → A) :
    mapFrac φ (combine d u v) = combine (φ ∘ d) (φ ∘ u) (φ ∘ v) := by
  simp only [combine,map_diff,map_sheet,Function.comp_apply]

theorem map_det (v : A × A × A) : φ (det v) = det (mapVec φ v) := by
  simp [det,mapVec]

theorem map_certificate (d u v : Fin 4 → A) :
    φ (certificate d u v) = certificate (φ ∘ d) (φ ∘ u) (φ ∘ v) := by
  have h := congrArg Fraction.num (map_combine φ d u v)
  change mapVec φ (combine d u v).num = _ at h
  rw [certificate, map_mul,map_prod,map_det,h,certificate]
  simp [J,map_ofNat]

end BeyondBox.CubicHessian
