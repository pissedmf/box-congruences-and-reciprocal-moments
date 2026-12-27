module

public import BeyondBox.SquareAlgebra.Witnesses
public import BeyondBox.SquareAlgebra.Integral
public import Mathlib.LinearAlgebra.Determinant

/-!
# Maximality of the explicit lattice
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra.Example

open Module Matrix NumberField

theorem maximal {A : Type*} [CommRing A] (B : Basis (Fin 5) ℤ A) (w : Fin 5 → A)
    (hw : Algebra.discr ℤ w = (n : ℤ)^2) (hd : (n : ℤ) ∣ Algebra.discr ℤ B) :
    ∃ E : Basis (Fin 5) ℤ A, ⇑E = w := by
  let j := (B.toMatrix w).det
  have hdet := Algebra.discr_of_matrix_vecMul (⇑B) (B.toMatrix w)
  rw [Basis.toMatrix_map_vecMul, hw] at hdet
  obtain ⟨k,hk⟩ := hd
  have he : (n : ℤ) = j * j * k := by
    apply mul_left_cancel₀ (by decide : (n : ℤ) ≠ 0)
    rw [← sq, hdet, hk]
    unfold j
    ring
  have hs : Squarefree (n : ℤ) := Int.squarefree_natCast.mpr n_squarefree
  have hu : IsUnit (B.det w) := by
    rw [Basis.det_apply]
    exact hs j ⟨k, he⟩
  obtain ⟨hli, hspan⟩ := (B.is_basis_iff_det).mpr hu
  exact ⟨Basis.mk hli hspan.ge, Basis.coe_mk _ _⟩

theorem lower_discr {A : Type*} [CommRing A] (B : Basis (Fin 5) ℤ A)
    {y : A} (h : g y = 0) (hm : Moments y) : (n : ℤ) ∣ Algebra.discr ℤ B := by
  have hc : IsCoprime (31 : ℤ) 2585830103 := ⟨-583897120, 7, by decide⟩
  rw [factorization, Nat.cast_mul]
  exact hc.mul_dvd (prime_witness B (by norm_num) h hm) (large_witness B h hm)

theorem integral_basis {K : Type*} [Field K] [NumberField K]
    (B : Basis (Fin 5) ℚ K) {y : K} (hb : ∀ i, B i = y ^ i.val) (h : g y = 0) :
    (∃ E : Basis (Fin 5) ℤ (𝓞 K), ∀ i, (E i : K) = family y (a₁₁ y) (b y) i) ∧
    NumberField.discr K = (n : ℤ)^2 := by
  let z : 𝓞 K := ⟨y, y_integral h⟩
  let u : 𝓞 K := ⟨a₁₁ y, a₁₁_integral h⟩
  let v : 𝓞 K := ⟨b y, b_integral h⟩
  have hz₀ : algebraMap (𝓞 K) K z = y := rfl
  have hu₀ : algebraMap (𝓞 K) K u = a₁₁ y := rfl
  have hv₀ : algebraMap (𝓞 K) K v = b y := rfl
  have hz : g z = 0 := by
    apply RingOfIntegers.ext
    simpa only [g, hz₀, RingOfIntegers.coe_eq_algebraMap, map_add, map_sub, map_mul, map_pow,
      map_ofNat, map_zero] using h
  have h₃ : z^3 = -2 + z + 4*z^2 + 11*u := by
    apply RingOfIntegers.ext
    simp only [hz₀, hu₀, map_add, map_neg, map_mul, map_pow,
      map_ofNat, a₁₁]
    ring
  have h₄ : z^4 = 80 - 42*z - 181*z^2 - 440*u + 77*v := by
    apply RingOfIntegers.ext
    simp only [hz₀, hu₀, hv₀, map_add, map_sub, map_mul, map_pow,
      map_ofNat, b_eq, a₁₁]
    ring
  have hm : Moments z := integer_moments B hb h
  have hw := lattice_discr hm h₃ h₄
  let e := Fintype.equivOfCardEq
    ((finrank_eq_card_basis (integralBasis K)).symm.trans (finrank_eq_card_basis B))
  let B₀ := (RingOfIntegers.basis K).reindex e
  obtain ⟨E, hE⟩ := maximal B₀ _ hw (lower_discr B₀ hz hm)
  constructor
  · refine ⟨E, ?_⟩
    rw [hE]
    intro i
    change algebraMap (𝓞 K) K (family z u v i) = _
    fin_cases i <;> simp [family, hz₀, hu₀, hv₀]
  · rw [← NumberField.discr_eq_discr K E, hE]
    exact hw

end BeyondBox.SquareAlgebra.Example
