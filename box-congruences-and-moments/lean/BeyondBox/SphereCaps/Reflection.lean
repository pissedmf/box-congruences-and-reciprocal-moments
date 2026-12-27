module

public import BeyondBox.SphereCaps.Motion
public import BeyondBox.SphereBands.Arc
public import Mathlib.Tactic.LinearCombination

/-!
# Connecting two points on a rational metric sphere
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BeyondBox.SphereBands.Quadric
open scoped Classical

namespace BeyondBox.SphereCaps

namespace Form

variable (Q : Form) {F : Type} [CommRing F] [Algebra ℚ F]

def polar (v w : Vec F) : F := ∑ i, Q.grad v i * w i

theorem polar_comm (v w : Vec F) : Q.polar v w = Q.polar w v := by
  have h₁ := Q.q_add v w
  have h₂ := Q.q_add w v
  rw [add_comm w v] at h₂
  unfold polar
  linear_combination h₂ - h₁

theorem polar_scale (v w : Vec F) (a : F) :
    Q.polar v (a • w) = a * Q.polar v w := by
  simp only [polar,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem polar_self (v : Vec F) : Q.polar v v = 2 * Q.q v := by
  have h := Q.q_sub v v
  rw [sub_self,q_zero] at h
  unfold polar
  linear_combination h

theorem reflect_norm (v w : Vec F) :
    Q.q (fun i => Q.q w * v i - Q.polar v w * w i) = Q.q w ^ 2 * Q.q v := by
  have hs (a : F) (v : Vec F) : Q.q (a • v) = a ^ 2 * Q.q v := Q.q_scale a v
  change Q.q (Q.q w • v - Q.polar v w • w) = _
  rw [Q.q_sub,hs,hs]
  change _ - Q.polar (Q.polar v w • w) (Q.q w • v) = _
  rw [Q.polar_scale,Q.polar_comm _ v,Q.polar_scale]
  ring

theorem reflect_to (v w : Vec F) (h : Q.q v = Q.q w) :
    Q.polar v (v-w) = Q.q (v-w) := by
  have hp : Q.polar v (v-w) = Q.polar v v - Q.polar v w := by
    simp [polar,mul_sub,sum_sub_distrib]
  rw [hp,Q.polar_self,Q.q_sub,Q.polar_comm,h]
  unfold polar
  ring

abbrev Parameter := BeyondBox.SphereBands.Quadric.Poly

theorem eval_q (v : Vec Parameter) (s : ℂ) :
    ev s (Q.q v) = Q.q (fun i => ev s (v i)) := by
  simp [q,ev]

theorem eval_polar (v w : Vec Parameter) (s : ℂ) :
    ev s (Q.polar v w) = Q.polar (fun i => ev s (v i)) (fun i => ev s (w i)) := by
  simp [polar,grad,ev]

/-- A polynomial path with a moving norm factor normalized at both ends.
The isotropic chord gives a line, the other case a varying reflection. -/
theorem arc {v w : Vec ℂ} (h : Q.q v = Q.q w) :
    ∃ (p : Vec Parameter) (a : Parameter),
      (∀ i, ev 0 (p i) = v i) ∧ (∀ i, ev 1 (p i) = w i) ∧
        ev 0 a = 1 ∧ ev 1 a = 1 ∧ ∀ z, Q.q (fun i => ev z (p i)) = ev z a ^ 2 * Q.q v := by
  let d := v-w
  have hd : Q.polar v d = Q.q d := Q.reflect_to v w h
  by_cases he : Q.q d = 0
  · let p : Vec Parameter := fun i => C (v i) - X () * C (d i)
    refine ⟨p,1,by simp [p],by simp [p,d],by simp,by simp,?_⟩
    intro z
    have hz : (fun i => ev z (p i)) = v - z • d := by funext i; simp [p]
    have hq : Q.q (z • d) = 0 := by
      rw [show Q.q (z • d) = z^2 * Q.q d from Q.q_scale _ _,he,mul_zero]
    have hp : Q.polar (z • d) v = 0 := by rw [Q.polar_comm,Q.polar_scale,hd,he,mul_zero]
    unfold polar at hp
    rw [hz,Q.q_sub,hq,hp,map_one]
    ring
  obtain ⟨u,hu,ho⟩ := orthogonal_real (d := 3) le_rfl (Q.grad v)
  let b : Vec ℂ := fun i => (u i : ℂ)
  have hb : Q.q b ≠ 0 := by
    unfold b
    rw [← q_real_complex]
    exact Complex.ofReal_ne_zero.mpr (Q.q_pos hu).ne'
  have hz : Q.polar v b = 0 := ho
  let t : Vec Parameter := fun i => (1-X ()) * C (b i) + X () * C (d i)
  let a : Parameter := (1-X ()) * C ((Q.q b)⁻¹) + X () * C ((Q.q d)⁻¹)
  let m : Vec Parameter := fun i => C (v i)
  let p : Vec Parameter := fun i => a * (Q.q t * m i - Q.polar m t * t i)
  refine ⟨p,a*Q.q t,?_,?_,?_,?_,?_⟩
  · intro i
    simp [p,a,t,m,eval_q,eval_polar,hz,inv_mul_cancel_left₀ hb]
  · intro i
    have hi : Q.q d*v i - Q.polar v d*d i = Q.q d*w i := by
      rw [hd,← mul_sub,show v i - d i = w i by simp [d]]
    simp [p,a,t,m,eval_q,eval_polar,hi,inv_mul_cancel_left₀ he]
  · simp [a,t,eval_q,inv_mul_cancel₀ hb]
  · simp [a,t,eval_q,inv_mul_cancel₀ he]
  intro z
  simp only [p,map_mul,map_sub,eval_q,eval_polar,m,ev_const]
  rw [Q.q_scale,Q.reflect_norm,mul_pow,mul_assoc]

end Form

end BeyondBox.SphereCaps
