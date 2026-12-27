module

public import BeyondBox.SquareAlgebra.Pullback
public import BeyondBox.SquareAlgebra.Differentials
public import Mathlib.Tactic.LinearCombination

/-!
# Change of frame for the pulled-back logarithmic forms
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron

variable {K : Type*} [Field K]

private theorem transition_linear (z w : K) (a b : Vec K) (r : K × K) :
    Vec.combine ((transition z w a).scale (z^2)) ((transition z w b).scale (z^2)) r =
    transition z w (Vec.combine a b (z^2*r.1,z^2*r.2)) := by
  apply Vec.ext <;> simp only [transition, Vec.combine, Vec.scale, Vec.add] <;> ring

private theorem transition_recover (D : Derivation ℤ K K) {z t w : K} (hz : z*t = 1)
    (a : Vec K) (hx : (transition z w a).x = D z)
    (hy : (transition z w a).y = D (z^3*w)) :
    a.x = D t ∧ a.y = D w := by
  have h : z ≠ 0 := left_ne_zero_of_mul_eq_one hz
  have he : D z = -z^2 * D t := by rw [D.leibniz_of_mul_eq_one hz, smul_eq_mul]
  simp only [transition, he] at hx
  have ha := mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 h)) hx
  refine ⟨ha, mul_left_cancel₀ (pow_ne_zero 3 h) ?_⟩
  simp only [transition, ha, D.leibniz, D.leibniz_pow, he, nsmul_eq_mul, smul_eq_mul] at hy
  linear_combination hy

theorem recover_over_T (D : Derivation ℤ K K) {z t w : K} (hz : z*t = 1) (r : K × K)
    (hx : (Vec.combine (onT z (z^3*w) (L₁ z 1 (z^3*w)))
      (onT z (z^3*w) (L₂ z 1 (z^3*w))) r).x = D z)
    (hy : (Vec.combine (onT z (z^3*w) (L₁ z 1 (z^3*w)))
      (onT z (z^3*w) (L₂ z 1 (z^3*w))) r).y = D (z^3*w)) :
    let a := Vec.combine (onD t w (L₁ 1 t w)) (onD t w (L₂ 1 t w)) (z^2*r.1, z^2*r.2)
    a.x = D t ∧ a.y = D w := by
  rw [overlap₁ t w z hz, overlap₂ t w z hz, transition_linear] at hx hy
  exact transition_recover D hz _ hx hy

private theorem d_const (D : Derivation ℤ K K) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : K) = 0 := D.map_natCast n

variable [CharZero K]

theorem recover_duals (D : Derivation ℤ K K) {u v : K} (hf : F u v ≠ 0) (r : K × K)
    (hx : (Vec.combine (firstCol u v) (secondCol u v) r).x = D (2*u+15))
    (hy : (Vec.combine (firstCol u v) (secondCol u v) r).y = D (v+90)) :
    r.1 = dual₁ u v D ∧ r.2 = dual₂ u v D := by
  have hd : delta u v ≠ 0 := by rw [delta_eq]; exact mul_ne_zero (by norm_num) hf
  rw [map_add, D.leibniz, d_const D 2, d_const D 15, smul_eq_mul, smul_zero, add_zero, add_zero] at hx
  rw [map_add, d_const D 90, add_zero] at hy
  unfold dual₁ dual₂
  rw [← hx, ← hy, eq_div_iff hd, eq_div_iff hd]
  constructor <;> simp only [delta, Vec.cross, Vec.combine, Vec.scale, Vec.add] <;> ring

end BeyondBox.SquareAlgebra
