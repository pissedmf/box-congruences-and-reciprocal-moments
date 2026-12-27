module

public import BeyondBox.SquareAlgebra.Syzygies

/-!
# Logarithmic frames on both weight-one charts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

variable {K : Type*} [CommRing K]

/-- Components in coordinates t,w, followed by the logarithmic normal component. -/
def onD (t w : K) (a : Vec K) : Vec K :=
  ⟨a.y - t*a.x, a.z - 3*w*a.x, -9*a.x⟩

/-- Components in coordinates d,w on the other weight-one chart. -/
def onT (d w : K) (a : Vec K) : Vec K :=
  ⟨a.x - d*a.y, a.z - 3*w*a.y, -9*a.y⟩

def rowD (t w : K) : Vec K := ⟨(grad 1 t w).y, (grad 1 t w).z, -Rc 1 t w⟩

def rowT (d w : K) : Vec K := ⟨(grad d 1 w).x, (grad d 1 w).z, -Rc d 1 w⟩

theorem cross_D (t w : K) :
    (onD t w (L₁ 1 t w)).cross (onD t w (L₂ 1 t w)) = (rowD t w).scale 243 := by
  have h (a b : Vec K) : (onD t w a).cross (onD t w b) =
      ⟨-9*(a.cross b).y, -9*(a.cross b).z, (Euler 1 t w).dot (a.cross b)⟩ := by
    apply Vec.ext <;> simp only [Vec.cross, Vec.dot, onD, Euler] <;> ring
  rw [h, columns_det, columns_cross]
  apply Vec.ext <;> simp only [Vec.scale, rowD] <;> ring

theorem cross_T (d w : K) :
    (onT d w (L₁ d 1 w)).cross (onT d w (L₂ d 1 w)) = (rowT d w).scale (-243) := by
  have h (a b : Vec K) : (onT d w a).cross (onT d w b) =
      ⟨9*(a.cross b).x, 9*(a.cross b).z, -(Euler d 1 w).dot (a.cross b)⟩ := by
    apply Vec.ext <;> simp only [Vec.cross, Vec.dot, onT, Euler] <;> ring
  rw [h, columns_det, columns_cross]
  apply Vec.ext <;> simp only [Vec.scale, rowT] <;> ring

theorem log_frame_D (t w : K) (h : IsUnit (243 : K)) (hs : ∃ n : Vec K, n.dot (rowD t w) = 1)
    (x : Vec K) : x.x * (grad 1 t w).y + x.y * (grad 1 t w).z = x.z * Rc 1 t w ↔
    ∃! c, Vec.combine (onD t w (L₁ 1 t w)) (onD t w (L₂ 1 t w)) c = x := by
  rw [← Vec.basis_of_cross _ _ _ h (cross_D t w) hs]
  simp only [Vec.dot, rowD, mul_neg, ← sub_eq_add_neg, sub_eq_zero]

theorem log_frame_T (d w : K) (h : IsUnit (243 : K)) (hs : ∃ n : Vec K, n.dot (rowT d w) = 1)
    (x : Vec K) : x.x * (grad d 1 w).x + x.y * (grad d 1 w).z = x.z * Rc d 1 w ↔
    ∃! c, Vec.combine (onT d w (L₁ d 1 w)) (onT d w (L₂ d 1 w)) c = x := by
  rw [← Vec.basis_of_cross _ _ _ h.neg (cross_T d w) hs]
  simp only [Vec.dot, rowT, mul_neg, ← sub_eq_add_neg, sub_eq_zero]

/-- Jacobian for (t,w) ↦ (1/t,w/t³), including the logarithmic correction
from the rescaling of the equation by t⁻⁹. Here z = 1/t. -/
def transition (z w : K) (a : Vec K) : Vec K :=
  ⟨-z^2*a.x, z^3*a.y - 3*z^4*w*a.x, a.z - 9*z*a.x⟩

def weighted (z : K) (a : Vec K) : Vec K := ⟨z^3*a.x, z^3*a.y, z^5*a.z⟩

theorem weight₁ (d t w z : K) :
    L₁ (z*d) (z*t) (z^3*w) = weighted z (L₁ d t w) := by
  apply Vec.ext <;> simp only [weighted, L₁] <;> ring

theorem weight₂ (d t w z : K) :
    L₂ (z*d) (z*t) (z^3*w) = weighted z (L₂ d t w) := by
  apply Vec.ext <;> simp only [weighted, L₂] <;> ring

theorem on_overlap (t w z : K) (hz : z*t = 1) (a : Vec K) :
    onT z (z^3*w) (weighted z a) = (transition z w (onD t w a)).scale (z^2) := by
  have e : z * (a.y - t*a.x) = z*a.y - a.x := by
    rw [mul_sub, ← mul_assoc, hz, one_mul]
  have e' : onT z (z^3*w) (weighted z a) =
      ⟨-z^3*(z*a.y - a.x),
       z^5*(a.z - 3*w*a.x) - 3*z^5*w*(z*a.y - a.x),
       z^2*(-9*a.x - 9*(z*a.y - a.x))⟩ := by
    apply Vec.ext <;> simp only [weighted, onT] <;> ring
  rw [e', ← e]
  apply Vec.ext <;> simp only [transition, Vec.scale, onD] <;> ring

theorem overlap₁ (t w z : K) (hz : z*t = 1) :
    onT z (z^3*w) (L₁ z 1 (z^3*w)) =
    (transition z w (onD t w (L₁ 1 t w))).scale (z^2) := by
  have e := weight₁ 1 t w z
  rw [mul_one, hz] at e
  rw [e, on_overlap t w z hz]

theorem overlap₂ (t w z : K) (hz : z*t = 1) :
    onT z (z^3*w) (L₂ z 1 (z^3*w)) =
    (transition z w (onD t w (L₂ 1 t w))).scale (z^2) := by
  have e := weight₂ 1 t w z
  rw [mul_one, hz] at e
  rw [e, on_overlap t w z hz]

end BeyondBox.SquareAlgebra
