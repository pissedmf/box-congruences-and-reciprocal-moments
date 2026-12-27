module

public import BeyondBox.SquareAlgebra.Frame
public import BeyondBox.Icosahedron.Quintic
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Two syzygies of the centered branch polynomial
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron Polynomial

variable {K : Type*} [CommRing K]

/-- Eight times the centered polynomial, avoiding denominators. -/
def Rc (d t w : K) : K :=
  96875*d^8*t + 422907*d^6*t^3 - 6250*d^6*w - 1319*d^4*t^5 - 103132*d^4*t^2*w +
    d^2*t^7 + 166*d^2*t^4*w + 8244*d^2*t*w^2 - 4*t^3*w^2 - 216*w^3

def grad (d t w : K) : Vec K :=
  ⟨775000*d^7*t + 2537442*d^5*t^3 - 37500*d^5*w - 5276*d^3*t^5 - 412528*d^3*t^2*w +
    2*d*t^7 + 332*d*t^4*w + 16488*d*t*w^2,
   96875*d^8 + 1268721*d^6*t^2 - 6595*d^4*t^4 - 206264*d^4*t*w + 7*d^2*t^6 +
    664*d^2*t^3*w + 8244*d^2*w^2 - 12*t^2*w^2,
   -6250*d^6 - 103132*d^4*t^2 + 166*d^2*t^4 + 16488*d^2*t*w - 8*t^3*w - 648*w^2⟩

def Euler (d t w : K) : Vec K := ⟨d, t, 3*w⟩

def L₁ (d t w : K) : Vec K :=
  ⟨-4*(296*d^2*t - 27*w),
   -2*d*(1125*d^2 + 151*t^2),
   -3*d*(11625*d^4 + 10920*d^2*t^2 - 9*t^4 - 916*t*w)⟩

def L₂ (d t w : K) : Vec K :=
  ⟨d*(75*d^2 - 7*t^2),
   -2*(1173*d^2*t - t^3 - 81*w),
   -3*(9021*d^4*t + 15*d^2*t^3 - 687*d^2*w + t^2*w)⟩

set_option maxHeartbeats 800000 in
theorem centered_branch (d u v : K) : Rc d (2*u + 15*d) (v + 90*d^3) = 8 * R d u v := by
  unfold Rc R
  ring

theorem weighted_euler (d t w : K) : (Euler d t w).dot (grad d t w) = 9 * Rc d t w := by
  simp only [Vec.dot, Euler, grad, Rc]
  ring

set_option maxHeartbeats 500000 in
theorem columns_cross (d t w : K) :
    (L₁ d t w).cross (L₂ d t w) = (grad d t w).scale (-27) := by
  apply Vec.ext <;> simp only [L₁, L₂, Vec.cross, Vec.scale, grad] <;> ring

theorem columns_det (d t w : K) :
    (Euler d t w).dot ((L₁ d t w).cross (L₂ d t w)) = -243 * Rc d t w := by
  rw [columns_cross, Vec.dot_scale, weighted_euler]
  ring

theorem original_det (d u v : K) :
    let t := 2*u + 15*d
    let w := v + 90*d^3
    (Euler d t w).dot ((L₁ d t w).cross (L₂ d t w)) = -1944 * R d u v := by
  dsimp only
  rw [columns_det, centered_branch]
  ring

set_option maxHeartbeats 600000 in
theorem syzygy₁ (d t w : K) : (L₁ d t w).dot (grad d t w) = 0 := by
  simp only [L₁, Vec.dot, grad]
  ring

set_option maxHeartbeats 600000 in
theorem syzygy₂ (d t w : K) : (L₂ d t w).dot (grad d t w) = 0 := by
  simp only [L₂, Vec.dot, grad]
  ring

set_option maxHeartbeats 600000 in
theorem partial_d (d t w : K) :
    (derivative (Rc X (C t) (C w))).eval d = (grad d t w).x := by
  simp [Rc, grad, derivative_mul, derivative_pow]
  ring

set_option maxHeartbeats 600000 in
theorem partial_t (d t w : K) :
    (derivative (Rc (C d) X (C w))).eval t = (grad d t w).y := by
  simp [Rc, grad, derivative_mul, derivative_pow]
  ring

set_option maxHeartbeats 600000 in
theorem partial_w (d t w : K) :
    (derivative (Rc (C d) (C t) X)).eval w = (grad d t w).z := by
  simp [Rc, grad, derivative_mul, derivative_pow]
  ring

end BeyondBox.SquareAlgebra
