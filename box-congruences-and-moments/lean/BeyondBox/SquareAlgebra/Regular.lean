module

public import BeyondBox.SquareAlgebra.Charts
public import BeyondBox.SquareAlgebra.Lift
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Integral points avoid the omitted locus at good primes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron

section Ring
variable {K : Type*} [CommRing K]

theorem Rc_weight (d t w z : K) :
    Rc (z*d) (z*t) (z^3*w) = z^9 * Rc d t w := by
  unfold Rc
  ring

theorem grad_z_weight (d t w z : K) :
    (grad (z*d) (z*t) (z^3*w)).z = z^6 * (grad d t w).z := by
  simp only [grad]
  ring

set_option maxHeartbeats 500000 in
theorem grad_z_centered (d u v : K) :
    (grad d (2*u+15*d) (v+90*d^3)).z = 8 * Rv d u v := by
  simp only [grad, Rv, R₁, R₂]
  ring

end Ring

section Field
variable {K : Type*} [Field K]

/-- The criterion is homogeneous and can be tested on either chart. -/
def Regular (d t w : K) : Prop :=
  (d ≠ 0 ∨ t ≠ 0) ∧ (Rc d t w ≠ 0 ∨ (grad d t w).z ≠ 0)

theorem Regular.scale {d t w z : K} (h : Regular d t w) (hz : z ≠ 0) :
    Regular (z*d) (z*t) (z^3*w) := by
  refine ⟨h.1.imp (mul_ne_zero hz) (mul_ne_zero hz), ?_⟩
  rw [Rc_weight, grad_z_weight]
  exact h.2.imp (mul_ne_zero (pow_ne_zero _ hz)) (mul_ne_zero (pow_ne_zero _ hz))

theorem Regular.normal_D {d t w : K} (h : Regular d t w) (hd : d ≠ 0) :
    ∃ n : Vec K, n.dot (rowD (d⁻¹*t) ((d⁻¹)^3*w)) = 1 := by
  have hm := (h.scale (inv_ne_zero hd)).2
  rw [inv_mul_cancel₀ hd] at hm
  rcases hm with hr | hg
  · exact ⟨⟨0,0,(-Rc 1 (d⁻¹*t) ((d⁻¹)^3*w))⁻¹⟩,
      by simp only [Vec.dot, rowD, zero_mul, zero_add, inv_mul_cancel₀ (neg_ne_zero.mpr hr)]⟩
  · exact ⟨⟨0,((grad 1 (d⁻¹*t) ((d⁻¹)^3*w)).z)⁻¹,0⟩,
      by simp only [Vec.dot, rowD, zero_mul, zero_add, add_zero, inv_mul_cancel₀ hg]⟩

theorem Regular.normal_T {d t w : K} (h : Regular d t w) (ht : t ≠ 0) :
    ∃ n : Vec K, n.dot (rowT (t⁻¹*d) ((t⁻¹)^3*w)) = 1 := by
  have hm := (h.scale (inv_ne_zero ht)).2
  rw [inv_mul_cancel₀ ht] at hm
  rcases hm with hr | hg
  · exact ⟨⟨0,0,(-Rc (t⁻¹*d) 1 ((t⁻¹)^3*w))⁻¹⟩,
      by simp only [Vec.dot, rowT, zero_mul, zero_add, inv_mul_cancel₀ (neg_ne_zero.mpr hr)]⟩
  · exact ⟨⟨0,((grad (t⁻¹*d) 1 ((t⁻¹)^3*w)).z)⁻¹,0⟩,
      by simp only [Vec.dot, rowT, zero_mul, zero_add, add_zero, inv_mul_cancel₀ hg]⟩

theorem regular_of_local (d u v : K) (h2 : (2 : K) ≠ 0) (hdu : d ≠ 0 ∨ u ≠ 0)
    (hs : R d u v = 0 → d * J d u ≠ 0) :
    Regular d (2*u+15*d) (v+90*d^3) := by
  have h8 : (8 : K) ≠ 0 := by
    rw [show (8 : K) = 2^3 by ring]
    exact pow_ne_zero _ h2
  constructor
  · by_cases h : d = 0
    · have hu := hdu.resolve_left (not_not.mpr h)
      right
      rw [h, mul_zero, add_zero]
      exact mul_ne_zero h2 hu
    · exact Or.inl h
  · rw [centered_branch, grad_z_centered]
    by_cases h : R d u v = 0
    · exact Or.inr (mul_ne_zero h8 (R_simple _ _ _ h2 (hs h) h))
    · exact Or.inl (mul_ne_zero h8 h)

end Field

theorem regular_mod {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {d u v : ℤ} (hdu : IsCoprime d u)
    (hs : (p : ℤ) ∣ R d u v → ¬ (p : ℤ) ∣ d * J d u) :
    Regular (d : ZMod p) (2*(u : ZMod p)+15*d) ((v : ZMod p)+90*(d : ZMod p)^3) := by
  apply regular_of_local (d : ZMod p) (u : ZMod p) (v : ZMod p) (two_ne_zero hp)
  · obtain ⟨a,b,h⟩ := hdu
    have h' : ((a*d+b*u : ℤ) : ZMod p) = 1 := by rw [h, Int.cast_one]
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul] at h'
    by_contra! hh
    simp [hh.1, hh.2] at h'
  · intro hr
    have h := hs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [cast_R]; exact hr))
    have he := mt (ZMod.intCast_zmod_eq_zero_iff_dvd (d * J d u) p).mp h
    rwa [Int.cast_mul, cast_J] at he

end BeyondBox.SquareAlgebra
