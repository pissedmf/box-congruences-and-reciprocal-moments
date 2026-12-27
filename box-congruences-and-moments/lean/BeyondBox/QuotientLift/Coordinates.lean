module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Coordinate pullbacks for extensions by powers of A₅
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

abbrev FivePerm := Perm (Fin 5)

abbrev A5 := alternatingGroup (Fin 5)

/-- The coordinate conjugation data of a group extension by a power of `A₅`.
The component at `i` transports from `i` to `action (π g) i`. -/
structure Coordinates (G J I : Type*) [Group G] [Group J] where
  π : G →* J
  onto : Surjective π
  action : J →* Perm I
  p : G → I → FivePerm
  mul : ∀ g h i, p (g * h) i = p g (action (π h) i) * p h i
  inc : (I → A5) →* G
  proj_inc : ∀ x, π (inc x) = 1
  p_inc : ∀ x i, p (inc x) i = x i
  ker : ∀ g, π g = 1 → ∃ x, inc x = g

variable {G J I : Type*} [Group G] [Group J]

namespace Coordinates

variable (D : Coordinates G J I)

@[simp] lemma p_one (i : I) : D.p 1 i = 1 := by
  simpa using D.p_inc 1 i

lemma p_mul_ker (g h : G) (hh : D.π h = 1) (i : I) :
    D.p (g * h) i = D.p g i * D.p h i := by
  rw [D.mul, hh, map_one, Perm.one_apply]

lemma exists_right (g h : G) (e : D.π g = D.π h) : ∃ x, g * D.inc x = h := by
  obtain ⟨x, hx⟩ := D.ker (g⁻¹ * h) (by rw [map_mul, map_inv, e, inv_mul_cancel])
  exact ⟨x, by rw [hx, mul_inv_cancel_left]⟩

lemma p_mul_inc (g : G) (x : I → A5) (i : I) :
    D.p (g * D.inc x) i = D.p g i * x i := by
  rw [D.p_mul_ker g _ (D.proj_inc x), D.p_inc]

lemma ext (g h : G) (e : D.π g = D.π h) (f : ∀ i, D.p g i = D.p h i) : g = h := by
  obtain ⟨x, rfl⟩ := D.exists_right g h e
  have x1 : x = 1 := by
    funext i
    apply Subtype.ext
    apply mul_left_cancel (a := D.p g i)
    simpa [D.p_mul_inc] using (f i).symm
  rw [x1, map_one, mul_one]

/-- Signs are already defined on the quotient, even for a nonsplit extension. -/
def χ (j : J) (i : I) : ℤˣ := Perm.sign (D.p (surjInv D.onto j) i)

lemma sign_p (g : G) (i : I) : Perm.sign (D.p g i) = D.χ (D.π g) i := by
  obtain ⟨x, h⟩ := D.exists_right (surjInv D.onto (D.π g)) g (surjInv_eq _ _)
  conv_lhs => rw [← h, D.p_mul_inc, map_mul]
  rw [show Perm.sign (x i : FivePerm) = 1 from (x i).property, mul_one]
  rfl

@[simp] lemma χ_one (i : I) : D.χ 1 i = 1 := by
  simpa using (D.sign_p 1 i).symm

lemma χ_mul (j k : J) (i : I) :
    D.χ (j * k) i = D.χ j (D.action k i) * D.χ k i := by
  obtain ⟨g, rfl⟩ := D.onto j
  obtain ⟨h, rfl⟩ := D.onto k
  rw [← map_mul, ← D.sign_p, D.mul, map_mul, D.sign_p, D.sign_p]

/-- Every compatible pair has a unique preimage. This is the pullback assertion
in coordinate form, with no choice of splitting. -/
theorem pullback (j : J) (v : I → FivePerm) (h : ∀ i, Perm.sign (v i) = D.χ j i) :
    ∃! g, D.π g = j ∧ ∀ i, D.p g i = v i := by
  obtain ⟨g, rfl⟩ := D.onto j
  let x : I → A5 := fun i ↦ ⟨(D.p g i)⁻¹ * v i, by
    show Perm.sign _ = 1
    rw [map_mul, map_inv, h, D.sign_p, inv_mul_cancel]⟩
  have hx (i : I) : D.p (g * D.inc x) i = v i := by
    rw [D.p_mul_inc]
    exact mul_inv_cancel_left _ _
  have he : D.π (g * D.inc x) = D.π g := by rw [map_mul, D.proj_inc, mul_one]
  exact ⟨_, ⟨he, hx⟩, fun y hy ↦ D.ext y _ (hy.1.trans he.symm)
    fun i ↦ (hy.2 i).trans (hx i).symm⟩

end Coordinates
end BeyondBox.QuotientLift
