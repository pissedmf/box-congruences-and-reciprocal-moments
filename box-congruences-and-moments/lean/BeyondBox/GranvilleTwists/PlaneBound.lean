module

public import BeyondBox.GranvilleTwists.PlaneSplit

/-!
# Uniform plane curve input and the integral collision estimate
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

namespace Plane

/-- The bounded-degree consequence of Bombieri--Pila for absolutely
irreducible plane curves of degree at least two, using Bézout with the
complex conjugate if the curve is not real. No dependence on a chosen
polynomial, coefficients or square parts is permitted. -/
def UniformPlaneBound (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ Q : Poly, Irreducible Q → 2 ≤ Q.totalDegree → Q.totalDegree ≤ n →
    ∀ P : ℝ, 1 ≤ P → ∀ S : Finset (ℤ × ℤ),
      (∀ z ∈ S, eval (xy z.1 z.2) Q = 0 ∧ (z.1.natAbs:ℝ) ≤ P ∧ (z.2.natAbs:ℝ) ≤ P) →
      (S.card:ℝ) ≤ C * P^(1/2+ε:ℝ)

variable {f : Polynomial ℤ}

def forget (z : IPair f) : ℤ × ℤ := (z.1.val,z.2.val)

theorem forget_injective : Function.Injective (forget (f := f)) := by
  intro z w h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem plane_bound (hf : 1 < (complexForm f).roots.toFinset.card)
    (H : UniformPlaneBound f.natDegree) : BombieriPila (components hf) := by
  obtain ⟨C,hC,bound⟩ := H (1/4) (by norm_num)
  rw [show (1:ℝ)/2+1/4=3/4 by norm_num] at bound
  refine ⟨C,hC,?_⟩
  intro i P hP S hS
  change Curved f.natDegree at i
  rw [← card_image_of_injective S forget_injective]
  refine bound i.val i.property.1 i.property.2.1 i.property.2.2 P hP _ ?_
  intro w hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  obtain ⟨he,hx,hy⟩ := hS z hz
  exact ⟨he,(le_max_right _ _).trans hx,(le_max_right _ _).trans hy⟩

/-- On an active integral line the two square parts coincide. -/
theorem same_square_parts (hf : 1 < (complexForm f).roots.toFinset.card)
    {m l : ℕ} (hm : 0 < m) (z : IPair f)
    (hz : planeEq f m l z) (h : OnLine f m l z.1.val z.2.val) : m = l := by
  obtain ⟨a,b,-,hp,he⟩ := h.symmetry hf hm
  have hv : iValue f z.2 = iValue f z.1 := by
    unfold iValue
    rw [← he,hp]
  unfold planeEq at hz
  rw [hv] at hz
  have heq := mul_right_cancel₀ (show iValue f z.1 ≠ 0 from z.1.property) hz
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) (by exact_mod_cast heq.symm)

/-- Only the published uniform plane estimate and two distinct roots
are required for the collision part of the integral theorem. -/
theorem integral (hf : 1 < (complexForm f).roots.toFinset.card)
    (H : UniformPlaneBound f.natDegree) :
    CollisionBound 1 iHeight (iValue f) (integralFamily f) :=
  integral_collision hf (components hf) (plane_bound hf H)

end Plane

end BeyondBox.GranvilleTwists
