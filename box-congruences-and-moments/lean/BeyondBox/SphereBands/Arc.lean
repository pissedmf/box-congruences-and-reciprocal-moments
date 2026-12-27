module

public import BeyondBox.SphereBands.Deform
public import Mathlib.Tactic.LinearCombination

/-!
# Polynomial arcs on the equal-norm cone
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereBands

namespace Quadric

variable {d : ℕ} {K : Type*} [CommRing K]

def q (x : Fin d → K) := ∑ i, x i ^ 2

def b (x y : Fin d → K) := ∑ i, x i * y i

theorem combine (x y : Fin d → K) (a c : K) :
    q (fun i => a*x i + c*y i) = a^2*q x + (2*a*c)*b x y + c^2*q y := by
  unfold q b
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem scale (x : Fin d → K) (a : K) :
    q (fun i => a*x i) = a^2 * q x := by simp [q, mul_pow, mul_sum]

theorem reflect (x w : Fin d → K) :
    q (fun i => q w * x i + (-2*b x w)*w i) = (q w)^2 * q x := by
  rw [combine]
  ring

/-- A nonisotropic direction perpendicular to x exists over the complex
bilinear form too. Start with a coordinate unit and remove its projection. -/
theorem unit_perpendicular (hd : 3 ≤ d) {x : Fin d → ℂ} (hx : q x = 1) :
    ∃ v, q v = (1:ℂ) ∧ b x v = 0 := by
  have h : ∃ i, x i ^ 2 ≠ 1 := by
    by_contra! he
    have hh := hx
    simp [q, he] at hh
    omega
  obtain ⟨i, hi⟩ := h
  let y := fun j => if j = i then (1:ℂ) else 0
  have hq : q y = 1 := by simp [q, y, ite_pow]
  have hb : b x y = x i := by simp [b, y, mul_ite]
  let w := fun j => (-x i) * x j + (1:ℂ)*y j
  have hw : q w ≠ 0 := by
    unfold w
    rw [combine, hx, hb, hq]
    intro hz
    apply hi
    linear_combination -hz
  have hbw : b x w = 0 := by
    unfold w b
    calc
      _ = ∑ j, (-x i * (x j)^2 + x j * y j) := sum_congr rfl fun _ _ => by ring
      _ = 0 := by
        rw [sum_add_distrib, ← mul_sum, show (∑ j, x j ^ 2) = 1 from hx,
          show (∑ j, x j * y j) = x i from hb]
        ring
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (q w)⁻¹ (show 0 < 2 by decide)
  refine ⟨fun i => r * w i, by rw [scale, hr, inv_mul_cancel₀ hw], ?_⟩
  change ∑ j, x j * (r * w j) = 0
  simp_rw [mul_left_comm (x _) r]
  rw [← mul_sum, show (∑ j, x j*w j) = 0 from hbw, mul_zero]

abbrev Poly := MvPolynomial Unit ℂ

def ev (z : ℂ) : Poly →+* ℂ := eval (fun _ => z)

@[simp] theorem ev_const (z a : ℂ) : ev z (C a) = a := by simp [ev]
@[simp] theorem ev_X (z : ℂ) : ev z (X ()) = z := by simp [ev]

theorem ev_q (x : Fin d → Poly) (z : ℂ) :
    ev z (q x) = q (fun i => ev z (x i)) := by simp [q]

theorem ev_b (x y : Fin d → Poly) (z : ℂ) :
    ev z (b x y) = b (fun i => ev z (x i)) (fun i => ev z (y i)) := by simp [b]

/-- The numerator and common denominator of a spherical path. -/
structure Arc (x y : Fin d → ℂ) where
  p : Fin d → Poly
  s : Poly
  start : ∀ i, ev 0 (p i) = x i
  finish : ∀ i, ev 1 (p i) = y i
  s0 : ev 0 s = 1
  s1 : ev 1 s = 1
  norm : ∀ z, q (fun i => ev z (p i)) = (ev z s)^2
/-- If the chord is isotropic it is a line on the quadric. Otherwise
interpolate two reflecting directions and clear the varying denominator. -/
theorem arc (hd : 3 ≤ d) {x y : Fin d → ℂ} (hx : q x = 1) (hy : q y = 1) :
    Nonempty (Arc x y) := by
  let v := fun i => x i - y i
  have hb : 2 * b x v = q v := by
    have h : q y = q x + (-2)*b x v + q v := by
      have he : y = fun i => 1*x i + (-1)*v i := by funext i; unfold v; ring
      conv_lhs => rw [he, combine]
      ring
    rw [hx, hy] at h
    linear_combination h
  by_cases hv : q v = 0
  · let p : Fin d → Poly := fun i => C (x i) + (-X ()) * C (v i)
    refine ⟨⟨p, 1, by simp [p], ?_, by simp, by simp, ?_⟩⟩
    · intro i
      simp [p, v]
    intro z
    have he : (fun i => ev z (p i)) = fun i => 1*x i + (-z)*v i := by
      funext i
      simp [p]
    rw [he, combine, hx, hv, map_one]
    linear_combination (-z) * hb - z * hv
  obtain ⟨u, hu, hbu⟩ := unit_perpendicular hd hx
  let w : Fin d → Poly := fun i => (1-X ()) * C (u i) + X () * C (v i)
  let a : Poly := 1-X () + X () * C ((q v)⁻¹)
  let c : Fin d → Poly := fun i => C (x i)
  let p : Fin d → Poly := fun i => a * (q w * c i + (-2*b c w)*w i)
  refine ⟨⟨p, a*q w, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    simp [p, a, ev_q, ev_b, c, w, hu, hbu]
  · intro i
    have he : q v*x i + (-2*b x v)*v i = q v*y i := by
      rw [neg_mul, hb]
      unfold v
      ring
    simp only [p, a, map_mul, map_add, ev_q, ev_b, c, w, map_sub, map_one, ev_X,
      ev_const, sub_self, zero_mul, zero_add, one_mul, map_neg, map_ofNat]
    rw [he, inv_mul_cancel_left₀ hv]
  · simp [a, ev_q, w, hu]
  · simp [a, ev_q, w, inv_mul_cancel₀ hv]
  intro z
  simp only [p, map_mul, map_add, ev_q, ev_b, map_neg, map_ofNat, c, ev_const]
  rw [scale, reflect, hx, mul_one, mul_pow]

end Quadric

end BeyondBox.SphereBands
