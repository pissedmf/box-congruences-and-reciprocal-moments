module

public import BeyondBox.CubicFourier.Irreducible
public import BeyondBox.CubicFourier.Signs
public import BeyondBox.Icosahedron.Branch
public import Mathlib.Algebra.GroupWithZero.Invertible

/-!
# The affine changes of variable and the discriminant of each translated sheet
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open Polynomial Icosahedron

variable {k L : Type*} [Field k] [Field L]

theorem cubic_vieta (u : k) (x : Fin 3 → k) (hi : Function.Injective x)
    (hr : ∀ i, F u (x i) = 0) :
    F₂ u = 27 * (x 0 + x 1 + x 2) ∧
    F₁ u = -27 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) ∧
    F₀ u = 27 * x 0 * x 1 * x 2 := by
  have h (i j : Fin 3) (hij : i ≠ j) :
      F₁ u + F₂ u * (x i + x j) - 27 * (x i ^ 2 + x i * x j + x j ^ 2) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne hij))
    rw [mul_zero]
    unfold F at hr
    linear_combination hr i - hr j
  have h01 := h 0 1 (by decide)
  have h12 := h 1 2 (by decide)
  have h₂ : F₂ u = 27 * (x 0 + x 1 + x 2) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne (show (0 : Fin 3) ≠ 2 by decide)))
    linear_combination h01 - h12
  have h₁ : F₁ u = -27 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) := by
    linear_combination h01 - (x 0 + x 1) * h₂
  refine ⟨h₂,h₁,?_⟩
  unfold F at hr
  linear_combination hr 0 - x 0 * h₁ - x 0 ^ 2 * h₂

theorem vand_disc (u : k) (x : Fin 3 → k) (hi : Function.Injective x)
    (hr : ∀ i, F u (x i) = 0) :
    2 ^ 12 * A₀ u ^ 5 * B₀ u ^ 3 = 27 ^ 4 * vand x ^ 2 := by
  obtain ⟨h₂,h₁,h₀⟩ := cubic_vieta u x hi hr
  rw [← cubicDisc_F, h₂, h₁, h₀]
  unfold cubicDisc vand
  ring

theorem map_FPoly (e : k ≃+* L) (u : k) :
    Polynomial.mapEquiv e (FPoly u) = FPoly (e u) := by
  change (FPoly u).map e.toRingHom = _
  rw [cubic_eq, cubic_eq]
  simp [F₀, F₁, F₂, map_ofNat]

variable {K : Type*} [Field K] [Algebra k[X] K] [IsFractionRing k[X] K]

def translate (K : Type*) [Field K] [Algebra k[X] K] (d c : k) : K :=
  algebraMap k[X] K (C d⁻¹ * X + C (c / d))

theorem translated_irreducible (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {d : k} (hd : d ≠ 0) (c : k) :
    Irreducible (FPoly (translate K d c)) := by
  let _ : Invertible d⁻¹ := invertibleOfNonzero (inv_ne_zero hd)
  let f := (Polynomial.algEquivCMulXAddC d⁻¹ (c / d)).toRingEquiv
  let e : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv f
  have ht : e (algebraMap k[X] K X) = translate K d c := by
    unfold e translate
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    simp [f]
  rw [← ht, ← map_FPoly]
  exact (MulEquiv.irreducible_iff _).mpr (generic_irreducible h2 h3)

end BeyondBox.CubicFourier
