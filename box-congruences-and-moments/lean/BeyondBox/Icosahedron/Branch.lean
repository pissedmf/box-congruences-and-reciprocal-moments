module

public import BeyondBox.Icosahedron.Weighted
public import Mathlib.Tactic.FieldSimp

/-!
# The cubic discriminant and simple roots away from DJ
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron

variable {K : Type*}

/-- Cubic discriminant in ascending coefficient order. -/
def cubicDisc [CommRing K] (a b c d : K) : K :=
  c ^ 2 * b ^ 2 - 4 * d * b ^ 3 - 4 * c ^ 3 * a - 27 * d ^ 2 * a ^ 2 + 18 * d * c * b * a

theorem cubicDisc_shift [CommRing K] (a b c d v : K) :
    cubicDisc (a + b*v + c*v^2 + d*v^3) (b + 2*c*v + 3*d*v^2) (c + 3*d*v) d =
      cubicDisc a b c d := by
  unfold cubicDisc
  ring

set_option maxHeartbeats 800000 in
theorem cubicDisc_F [CommRing K] (u : K) :
    cubicDisc (F₀ u) (F₁ u) (F₂ u) (-27) = 2 ^ 12 * A₀ u ^ 5 * B₀ u ^ 3 := by
  unfold cubicDisc F₀ F₁ F₂ A₀ B₀
  ring

section Field
variable [Field K]

theorem F_simple (u v : K) (h2 : (2 : K) ≠ 0) (hAB : A₀ u * B₀ u ≠ 0) (hF : F u v = 0) :
    F₁ u + 2 * F₂ u * v - 81 * v ^ 2 ≠ 0 := by
  intro h
  have e := (cubicDisc_shift (F₀ u) (F₁ u) (F₂ u) (-27) v).trans (cubicDisc_F u)
  have e₀ : F₀ u + F₁ u * v + F₂ u * v ^ 2 + -27 * v ^ 3 = 0 := by
    rw [neg_mul, ← sub_eq_add_neg]
    exact hF
  have e₁ : F₁ u + 2 * F₂ u * v + 3 * -27 * v ^ 2 = 0 := by
    rw [← h]
    ring
  rw [e₀, e₁] at e
  obtain ⟨hA, hB⟩ := mul_ne_zero_iff.mp hAB
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero 12 h2) (pow_ne_zero 5 hA)) (pow_ne_zero 3 hB)
  exact e.symm.trans (by simp [cubicDisc])

theorem R_simple (D U V : K) (h2 : (2 : K) ≠ 0) (hDJ : D * J D U ≠ 0)
    (hR : R D U V = 0) : R₁ D U + 2 * R₂ D U * V - 81 * V ^ 2 ≠ 0 := by
  obtain ⟨hD, hJ⟩ := mul_ne_zero_iff.mp hDJ
  rw [J_eq _ _ hD] at hJ
  rw [R_eq _ _ _ hD] at hR
  have hF := (mul_eq_zero.mp hR).resolve_left (pow_ne_zero 9 hD)
  have h := F_simple _ _ h2 (mul_ne_zero_iff.mp hJ).2 hF
  rw [R₁_eq _ _ hD, R₂_eq _ _ hD]
  convert mul_ne_zero (pow_ne_zero 6 hD) h using 1
  field_simp

end Field

end BeyondBox.Icosahedron
