module

public import BeyondBox.CubicSurface.Form

/-!
# Identifying the square-zero slope with the derivative of the actual cubic
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicSurface

open CubicFourier SquareAlgebra CubicHessian Icosahedron

section Taylor

variable {A : Type} [CommRing A]

set_option maxHeartbeats 900000 in
private theorem d_shift (d u v e : A) (he : e ^ 2 = 0) :
    R (d+e) u v = R d u v + e * Rd d u v := by
  have hz (n : ℕ) (h : 2 ≤ n) : e ^ n = 0 := pow_eq_zero_of_le h he
  rw [← sub_eq_zero]
  unfold R Rd
  ring_nf
  simp (disch := decide) [hz]

set_option maxHeartbeats 900000 in
private theorem u_shift (d u v e : A) (he : e ^ 2 = 0) :
    R d (u+e) v = R d u v + e * Ru d u v := by
  have hz (n : ℕ) (h : 2 ≤ n) : e ^ n = 0 := pow_eq_zero_of_le h he
  rw [← sub_eq_zero]
  unfold R Ru
  ring_nf
  simp (disch := decide) [hz]

end Taylor

variable {p : ℕ} [Fact p.Prime]

theorem slope_eq (x : Plane (p ^ 2)) (v : ZMod (p ^ 2)) :
    slope x v = gradient (reduce p x.1) (reduce p x.2) (reduce p v) := by
  have aux (a : Plane p) (ha : ∀ z, R (displace x z).1 (displace x z).2 v =
      R (displace x 0).1 (displace x 0).2 v + SquareAlgebra.step p (pairing z a)) :
      a = (Rd (reduce p x.1) (reduce p x.2) (reduce p v),
           Ru (reduce p x.1) (reduce p x.2) (reduce p v)) := by
    have hd := ha (1,0)
    have hu := ha (0,1)
    simp only [displace,pairing,Prod.fst_zero,Prod.snd_zero,map_zero,add_zero,
      one_mul,zero_mul,zero_add] at hd hu
    rw [d_shift _ _ _ _ (step_sq 1),step_mul,one_mul] at hd
    rw [u_shift _ _ _ _ (step_sq 1),step_mul,one_mul] at hu
    have hd' := (step_injective p (add_left_cancel hd)).symm
    have hu' := (step_injective p (add_left_cancel hu)).symm
    exact Prod.ext (hd'.trans (by simp [Rd,map_ofNat])) (hu'.trans (by simp [Ru,map_ofNat]))
  let den := Rv (reduce p x.1) (reduce p x.2) (reduce p v)
  have he : (affine_R x v).choose =
      (Rd (reduce p x.1) (reduce p x.2) (reduce p v),
       Ru (reduce p x.1) (reduce p x.2) (reduce p v)) :=
    aux _ (affine_R x v).choose_spec
  exact congrArg (fun t : Plane p => (-t.1 / den, -t.2 / den)) he

end BeyondBox.CubicSurface
