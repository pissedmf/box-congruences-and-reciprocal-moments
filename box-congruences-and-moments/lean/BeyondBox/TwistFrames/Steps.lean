module

public import BeyondBox.TwistFrames.Mass

/-!
# Local identities for the exact assigned density
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

open BeyondBox.TwistEuler

variable {n : ℕ} {A B : ℤ} {J : Finset (Fin (n+1))} (D : Colors A B J)

namespace Colors

variable (q : P n D.bad) {p h : ℕ}

theorem atom_identity (hp : p.Prime) (hh : 0 < h) :
    primitive p * D.atom q p h =
      (1-(p:ℝ)⁻¹) * ((p:ℝ)^(2*h))⁻¹ * D.number q p h := by
  rw [atom, ite_eq_right hh.ne', mul_left_comm, z_mul p hp,
    mul_comm 2 h,pow_mul]
  ring

theorem unassigned (p : ℕ) (hs : p ∉ q.val.support) :
    z0 D.r (R A B) D.bad p = primitive p * (1 - D.ratio q p) := by
  rw [support_eq] at hs
  by_cases hp : p.Prime
  · have hl : rootCount D.bad D.r (R A B) p 1 = R A B p 1 := by
      rw [rootCount,D.total, R,pow_one]
      simp
    rw [ratio,ite_eq_left hp,factor_zero (m_pos q) hp hs,zero_add,D.atom_zero,
      div_one,mul_sub,mul_one,D.atom_identity q hp one_pos,
      D.number_free q hp one_pos (Or.inl hs),z0,ite_eq_left hp]
    simp [density,hl,primitive,hp]
  · simp [ratio,z0,primitive,hp]

theorem bad_atom (hp : p.Prime) (hb : p ∈ D.bad) (hh : 0 < h) :
    primitive p * D.atom q p h = density D.r (R A B) D.bad p h := by
  rw [D.atom_identity q hp hh,D.number_free q hp hh (Or.inr hb),density,
    ite_eq_right hh.ne',rootCount,ite_eq_left hb]

private theorem good_atom (hp : p.Prime) (hs : p ∉ D.bad)
    (hm : p ∈ (m q).primeFactors) (hh : 0 < h) :
    primitive p * D.atom q p h =
      (1-(p:ℝ)⁻¹) * ((p:ℝ)^(2*h))⁻¹ * D.r p (q.val p).i := by
  rw [D.atom_identity q hp hh,D.number_good q hp hh hs hm]

theorem local_step (p : ℕ) (hs : p ∈ q.val.support) :
    localExact D.r (R A B) D.bad p (q.val p) =
      (p:ℝ)^(q.val p).h * (primitive p * D.atom q p (q.val p).h -
        primitive p * D.atom q p ((q.val p).h + 1)) := by
  have hp := (q.property p hs).1
  have hn := Finsupp.mem_support_iff.mp hs
  have hh := State.h_pos hn
  rw [localExact]
  split
  · rename_i hb
    rw [D.bad_atom q hp hb hh,D.bad_atom q hp hb (Nat.succ_pos _)]
  · rename_i hb
    have hm := hs
    rw [support_eq] at hm
    have h0 := hp.pos
    rw [D.good_atom q hp hb hm hh,D.good_atom q hp hb hm (Nat.succ_pos _),
      TwistEuler.localB,ite_eq_right hn,ite_eq_right hb,Nat.mul_succ,pow_add, mul_comm 2 (q.val p).h,pow_mul]
    field_simp

theorem assigned (hd : 4*A^3+27*B^2 ≠ 0) (p : ℕ) (hs : p ∈ q.val.support) :
    z0 D.r (R A B) D.bad p * TwistEuler.localA D.r (R A B) D.bad p (q.val p) =
      primitive p * (1-D.ratio q p) *
        ((p:ℝ)^(q.val p).h * D.atom q p (q.val p).h) := by
  have hp := (q.property p hs).1
  have hz := (D.bounds hd).z0_pos p
  have he := D.atom_next q hp
  rw [m_factorization] at he
  rw [TwistEuler.localA,ite_eq_right (Finsupp.mem_support_iff.mp hs),mul_comm,
    div_mul_cancel₀ _ hz.ne',D.local_step q p hs,he]
  ring

end Colors

end BeyondBox.TwistFrames
