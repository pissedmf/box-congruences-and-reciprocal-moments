module

public import BeyondBox.CubicSurface.Standard
public import BeyondBox.CubicHessian.Main
public import BeyondBox.CubicFourier.Kernel

/-!
# The integral template for the four shifted cubics and their slopes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicSurface

open Icosahedron CubicHessian SquareAlgebra MvPolynomial

def formula (k : Type) [CommRing k] : Rule k where
  a := R₀ (X 0) (X 1)
  b := R₁ (X 0) (X 1)
  c := R₂ (X 0) (X 1)
  lead := -27
  test := X 0 * J (X 0) (X 1)
  left := -Rd (X 0) (X 1) (X 2)
  right := -Ru (X 0) (X 1) (X 2)
  den := Rv (X 0) (X 1) (X 2)

def system {k : Type} [Field k] (b : Fin 4 → k × k) : Chart k 4 :=
  ⟨fun _ => formula k,b,![false,true,true,false]⟩

section Rings

variable {k K : Type} [CommRing k] [CommRing K] (ι : k →+* K) (d u v : K)

theorem map_formula : (formula k).map ι = formula K := by
  simp [formula,Rule.map,R₀,R₁,R₂,J,Rd,Ru,Rv,map_ofNat]

theorem formula_size (k : Type) [CommRing k] : (formula k).size ≤ (formula ℤ).size :=
  map_formula (Int.castRingHom k) ▸ Rule.size_map (formula ℤ) (Int.castRingHom k)

theorem cubic_eq : (formula k).cubic ι d u v = R d u v := by
  simp [Rule.cubic,formula,R_cubic,R₀,R₁,R₂,map_ofNat,sub_eq_add_neg]

theorem deriv_eq : (formula k).deriv ι d u v = Rv d u v := by
  simp [Rule.deriv,formula,Rv,R₁,R₂,map_ofNat]
  ring

theorem gate_eq : (formula k).gate ι d u = d * J d u := by
  simp [Rule.gate,formula,J]

theorem divisor_eq : (formula k).divisor ι d u v = Rv d u v := by
  simp [Rule.divisor,formula,Rv,R₁,R₂]

theorem pair_eq [Inv K] : (formula k).pair ι d u v =
    (-Rd d u v * (Rv d u v)⁻¹, -Ru d u v * (Rv d u v)⁻¹) := by
  rw [Rule.pair,divisor_eq]
  simp [formula,Rd,Ru]

end Rings

variable {k K : Type} [Field k] [Field K] (ι : k →+* K) (b : Fin 4 → k × k)

theorem smooth (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) : (system b).smooth ι := by
  intro i
  refine ⟨?_,?_⟩
  · change (-27 : k) ≠ 0
    apply mt (congrArg ι)
    rw [map_neg,map_ofNat,map_zero,show (27 : K) = 3 ^ 3 by ring]
    exact neg_ne_zero.mpr (pow_ne_zero _ h₃)
  · intro d u
    change (formula k).gate ι d u ≠ 0 → ∀ v, (formula k).cubic ι d u v = 0 →
      (formula k).deriv ι d u v ≠ 0
    simp_rw [gate_eq,cubic_eq,deriv_eq]
    exact fun h v hv => R_simple d u v h₂ h hv

theorem on_sheet (d u : K) (v : Fin 4 → K) (h₂ : (2 : K) ≠ 0)
    (h : ∀ i, R (d + ι (b i).1) (u + ι (b i).2) (v i) = 0 ∧
        (d + ι (b i).1) * J (d + ι (b i).1) (u + ι (b i).2) ≠ 0) :
    point d u v ∈ (system b).locus ι := by
  constructor
  · intro i
    change (formula k).cubic ι (d + ι (b i).1) (u + ι (b i).2) (v i) = 0
    rw [cubic_eq]
    exact (h i).1
  · intro i
    let D := d + ι (b i).1
    let U := u + ι (b i).2
    change (formula k).gate ι D U ≠ 0 ∧ (formula k).divisor ι D U (v i) ≠ 0
    rw [gate_eq,divisor_eq]
    exact ⟨(h i).2,R_simple _ _ _ h₂ (h i).2 (h i).1⟩

def combine {A : Type} [AddCommGroup A] (f : Fin 4 → A) := f 0 - f 1 - f 2 + f 3

theorem output_eq {L : Type} [CommRing L] [Inv L] (φ : k →+* L) (d u : L) (v : Fin 4 → L) :
    (system b).output φ (point d u v) =
    combine (fun i => (formula k).pair φ (d + φ (b i).1) (u + φ (b i).2) (v i)) := by
  rw [Chart.output,Fin.sum_univ_four]
  simp [combine,Chart.d,Chart.u,system,point,sub_eq_add_neg]
  rfl

end BeyondBox.CubicSurface
