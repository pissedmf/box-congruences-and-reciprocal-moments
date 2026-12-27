module

public import BeyondBox.Icosahedron.Collision

/-!
# Inertia at contacts of even and odd depth
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron


open SquareAlgebra

variable {A k : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field k]

/-- An inertia element fixing t in a decomposition R=t²e, with e nonzero
modulo the prime, fixes all integral roots. No Henselian hypothesis is needed. -/
theorem fixed_even (π : A →+* k) (σ : A →+* A) (hσ : ∀ a, π (σ a) = π a)
    {D U V t e x : A} (hDσ : σ D = D) (hUσ : σ U = U) (hVσ : σ V = V)
    (htσ : σ t = t) (ht : t ≠ 0) (he : π e ≠ 0) (hR : R D U V = t^2 * e)
    (h2 : (2 : k) ≠ 0) (hD : π D ≠ 0) (hJ : π (J D U) ≠ 0)
    (hx : scaled D U V x = 0) : σ x = x := by
  by_contra hne
  have hy := congrArg σ hx
  rw [map_scaled_value, hDσ, hUσ, hVσ, map_zero] at hy
  have hfirst := collision_first π hx hy (Ne.symm hne) (hσ x)
  rw [map_scaledFirst, scaledFirst_eq _ _ _ _ hD] at hfirst
  have hf := (mul_eq_zero.mp hfirst).resolve_left (pow_ne_zero _ hD)
  obtain ⟨z, hz, hz'⟩ := normalized_root π ht he hR h2 hD hJ hx hf
  have hs := congrArg σ hz
  rw [map_mul, map_scaledFirst, map_Eh, map_mul, hDσ, hUσ, hVσ, htσ] at hs
  have hpair :
      z * quotientAt D U V (σ x) x * Eh D U (σ x) +
      σ z * quotientAt D U V x (σ x) * Eh D U x = 0 := by
    apply mul_left_cancel₀ ht
    rw [mul_add, mul_zero, ← mul_assoc, ← mul_assoc, ← hz, ← mul_assoc t,
      ← mul_assoc t, ← hs, pair_derivative hx hy (Ne.symm hne), pair_derivative hy hx hne]
    ring
  have hx' := congrArg π hx
  rw [map_scaled_value, map_zero] at hx'
  rw [map_J_value] at hJ
  obtain ⟨_, hE, hc⟩ := double_units _ _ _ _ h2 hD hJ hx' hf
  have hm := congrArg π hpair
  rw [map_add, map_mul, map_mul, map_quotientAt π (hσ x).symm, map_Eh,
    map_mul, map_mul, map_quotientAt π (hσ x), map_Eh, hσ, hσ, map_zero, ← two_mul] at hm
  exact mul_ne_zero h2 (mul_ne_zero (mul_ne_zero hz' hc) hE) hm

/-- If the inertia element negates t, every root above a double point
is moved. The two roots of each such pair therefore exchange. -/
theorem moved_odd (π : A →+* k) (σ : A →+* A) (hσ : ∀ a, π (σ a) = π a)
    {D U V t e x : A} (hDσ : σ D = D) (hUσ : σ U = U) (hVσ : σ V = V)
    (htσ : σ t = -t) (ht : t ≠ 0) (he : π e ≠ 0) (hR : R D U V = t^2 * e)
    (h2 : (2 : k) ≠ 0) (hD : π D ≠ 0) (hJ : π (J D U) ≠ 0)
    (hx : scaled D U V x = 0)
    (hfirst : first (π U / π D) (π V / π D ^ 3) (π x / π D) = 0) :
    σ x ≠ x := by
  obtain ⟨z, hz, hz'⟩ := normalized_root π ht he hR h2 hD hJ hx hfirst
  intro h
  have hs := congrArg σ hz
  rw [map_mul, map_scaledFirst, map_Eh, map_mul, hDσ, hUσ, hVσ, htσ, h, hz,
    neg_mul, ← mul_neg] at hs
  have hm := congrArg π (mul_left_cancel₀ ht hs)
  rw [map_neg, hσ] at hm
  exact mul_ne_zero h2 hz' (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hm)

omit [IsIntegrallyClosed A] in
theorem fixed_simple (π : A →+* k) (σ : A →+* A) (hσ : ∀ a, π (σ a) = π a)
    {D U V x : A} (hDσ : σ D = D) (hUσ : σ U = U) (hVσ : σ V = V)
    (hx : scaled D U V x = 0) (hfirst : π (scaledFirst D U V x) ≠ 0) : σ x = x := by
  by_contra hne
  have hy := congrArg σ hx
  rw [map_scaled_value, hDσ, hUσ, hVσ, map_zero] at hy
  exact hfirst (collision_first π hx hy (Ne.symm hne) (hσ x))

end BeyondBox.Icosahedron
