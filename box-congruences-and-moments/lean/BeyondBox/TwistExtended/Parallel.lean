module

public import BeyondBox.TwistFrames.Main

/-!
# Rational zero directions in projective-root lattices
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistExtended

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

open TwistCensus

variable {A B : ℤ} {v w : Vec} {u₀ : ℕ} {r : Root}

theorem zero_direction (h : Q A B v = 0) :
    ∃ i : I A B, cross v (vec i) = 0 := by
  by_cases hb : v.2 = 0
  · exact ⟨none,by simp [cross,vec,hb]⟩
  have hq : TwistAsymptotic.quartic A B v.1 v.2 = 0 := by
    unfold Q TwistFrames.G at h
    unfold TwistAsymptotic.quartic
    exact_mod_cast h
  have hx : arg v ∈ finiteBranches A B :=
    (branches_exact A B _).mpr (quartic_root (by exact_mod_cast hb) hq)
  let t := (⟨arg v,hx⟩ : ↥(finiteBranches A B))
  refine ⟨some t,?_⟩
  have he : arg v = arg (signed t.val true) := (signed_arg _ _).symm
  rw [arg,arg,div_eq_div_iff (by exact_mod_cast hb)
    (by exact_mod_cast (signed_regular t.val true).2)] at he
  rw [cross,vec,sub_eq_zero]
  exact_mod_cast he

theorem span_parallel (hw : VPrim w) (h : cross v w = 0) (hs : Span u₀ r w) :
    Span u₀ r v := by
  obtain ⟨x,y,he⟩ := Int.isCoprime_iff_nat_coprime.mpr hw
  let d := x*v.1 + y*v.2
  unfold cross at h
  have h₁ : v.1 = d*w.1 := by
    unfold d
    linear_combination -v.1 * he + y * h
  have h₂ : v.2 = d*w.2 := by
    unfold d
    linear_combination -v.2 * he - x * h
  constructor
  · rw [h₂]
    exact dvd_mul_of_dvd_right hs.1 _
  · rw [h₁,h₂,mul_left_comm,← mul_sub]
    exact dvd_mul_of_dvd_right hs.2 _

end BeyondBox.TwistExtended
