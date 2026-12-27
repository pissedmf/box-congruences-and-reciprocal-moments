module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The two resolution charts at a branch crossing
-/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped Classical

namespace BeyondBox.GranvilleTwists

namespace Crossing

/-- A point on the local equation of the double cover. -/
structure Node (K : Type*) [Field K] where
  u : K
  v : K
  z : K
  equation : z^2 = u*v

variable {K : Type*} [Field K] {P D : Node K}

theorem Node.ext (hu : P.u = D.u) (hv : P.v = D.v) (hz : P.z = D.z) : P = D := by
  cases P
  cases D
  simp_all

/-- The incidence description uses a nonzero representative of the
projective direction on the tangent conic. -/
structure Incident (P D : Node K) : Prop where
  nonzero : D.u ≠ 0 ∨ D.v ≠ 0 ∨ D.z ≠ 0
  uv : P.u*D.v = P.v*D.u
  uz : P.u*D.z = P.z*D.u
  vz : P.v*D.z = P.z*D.v

def left (u t : K) : Node K := ⟨u,u*t^2,u*t,by ring⟩
def right (v s : K) : Node K := ⟨v*s^2,v,v*s,by ring⟩

def swap (P : Node K) : Node K := ⟨P.v,P.u,P.z,by rw [P.equation,mul_comm]⟩

theorem Incident.swap (h : Incident P D) : Incident (swap P) (swap D) where
  nonzero := by
    rcases h.nonzero with hu | hv | hz
    · exact Or.inr (Or.inl hu)
    · exact Or.inl hv
    · exact Or.inr (Or.inr hz)
  uv := h.uv.symm
  uz := h.vz
  vz := h.uz

theorem left_incident (u t : K) : Incident (left u t) (left 1 t) := by
  refine ⟨Or.inl one_ne_zero,?_,?_,?_⟩ <;> simp [left]
  ring

theorem right_incident (v s : K) : Incident (right v s) (right 1 s) :=
  (left_incident v s).swap

theorem left_chart (h : Incident P D) (hu : D.u ≠ 0) :
    ∃! t, P = left P.u t ∧ D = left D.u t := by
  let t := D.z / D.u
  have hz : D.z = D.u*t := (mul_div_cancel₀ _ hu).symm
  have hv : D.v = D.u*t^2 := by
    apply mul_left_cancel₀ hu
    rw [← D.equation,hz]
    ring
  have hv' : P.v = P.u*t^2 := by
    apply mul_right_cancel₀ hu
    rw [← h.uv,hv]
    ring
  have hz' : P.z = P.u*t := by
    apply mul_right_cancel₀ hu
    rw [← h.uz,hz]
    ring
  refine ⟨t,⟨Node.ext rfl hv' hz',Node.ext rfl hv hz⟩,?_⟩
  rintro s ⟨-,hs⟩
  apply mul_left_cancel₀ hu
  exact (congrArg Node.z hs).symm.trans hz

/-- The direction of a point on the conic belongs to one of the two
charts, including above the origin. -/
theorem charts (h : Incident P D) :
    (D.u ≠ 0 ∧ ∃! t, P = left P.u t ∧ D = left D.u t) ∨
    (D.v ≠ 0 ∧ ∃! s, P = right P.v s ∧ D = right D.v s) := by
  by_cases hu : D.u ≠ 0
  · exact Or.inl ⟨hu,left_chart h hu⟩
  have hv : D.v ≠ 0 := by
    intro hv
    have hz : D.z = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      rw [D.equation,hv,mul_zero]
    exact (h.nonzero.resolve_left hu).resolve_left (not_not.mpr hv) hz
  obtain ⟨s,⟨hp,hd⟩,hs⟩ := left_chart h.swap hv
  exact Or.inr ⟨hv,s,⟨congrArg swap hp,congrArg swap hd⟩,
    fun t ht ↦ hs t ⟨congrArg swap ht.1,congrArg swap ht.2⟩⟩

theorem overlap (u t : K) (ht : t ≠ 0) : left u t = right (u*t^2) t⁻¹ := by
  apply Node.ext <;> simp only [left,right] <;> field_simp

abbrev Poly := MvPolynomial Bool ℤ

def jac (u v : Poly) : Poly :=
  pderiv false u * pderiv true v - pderiv true u * pderiv false v

/-- On each chart the Jacobian numerator of the residue form equals
the entire denominator up to sign. This gives the local cancellation
in the crepant calculation. -/
theorem residue : jac (X false) (X false * X true^2) = 2*(X false * X true : Poly) ∧
    jac (X false * X true^2) (X false) = -2*(X false * X true : Poly) := by
  constructor <;> simp [jac,pderiv_X,sq] <;> ring

end Crossing

end BeyondBox.GranvilleTwists
