module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The saturated line in integral free coordinates
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.TwistProjection

variable {G I : Type*} [AddCommGroup G]

/-- The full preimage of the rational line through a nonzero free vector.
All torsion is retained. -/
def axis (q : G →+ I → ℤ) (P : G) : AddSubgroup G where
  carrier := {Q | ∀ i j, q Q i * q P j = q Q j * q P i}
  zero_mem' := by simp
  add_mem' := by
    intro Q R hQ hR i j
    simp only [map_add,Pi.add_apply,add_mul]
    rw [hQ i j,hR i j]
  neg_mem' := by
    intro Q hQ i j
    simp only [map_neg,Pi.neg_apply,neg_mul,hQ i j]

variable {q : G →+ I → ℤ} {P Q : G}

theorem self_axis (q : G →+ I → ℤ) (P : G) : P ∈ axis q P :=
  fun _ _ => mul_comm _ _

theorem kernel_axis (P : G) (h : q Q = 0) : Q ∈ axis q P := by
  intro i j
  simp [h]

theorem independent_of_outside (hp : q P ≠ 0) (ho : Q ∉ axis q P)
    (a b : ℤ) (n : ℕ) (hn : n ≠ 0) (he : n • (a • P + b • Q) = 0) :
    a = 0 ∧ b = 0 := by
  have eqn (i : I) : a*q P i + b*q Q i = 0 := by
    have h := congrArg (fun x => q x i) he
    simp only [map_nsmul,map_add,map_zsmul,map_zero,Pi.smul_apply,Pi.add_apply,Pi.zero_apply,
      zsmul_eq_mul,nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn)
  have hb : b = 0 := by
    by_contra h
    apply ho
    intro i j
    apply mul_left_cancel₀ h
    linear_combination q P j * eqn i - q P i * eqn j
  refine ⟨?_,hb⟩
  by_contra h
  apply hp
  funext i
  exact (mul_eq_zero.mp (show a*q P i = 0 by simpa [hb] using eqn i)).resolve_left h

/-- Dividing the cyclic image by a generator produces a primitive
integer coordinate with exactly the same kernel. -/
theorem primitive (f : G →+ ℤ) (hn : ∃ P, f P ≠ 0) :
    ∃ c : G →+ ℤ, (∃ P, c P = 1) ∧ ∀ P, c P = 0 ↔ f P = 0 := by
  obtain ⟨u,hu⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp f.range.isAddCyclic
  have hm (x : G) : ∃ n : ℤ, n*u.val = f x := by
    have hx : f.rangeRestrict x ∈ AddSubgroup.zmultiples u := by rw [hu]; trivial
    obtain ⟨n,he⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hm := congrArg (fun z : f.range => z.val) he
    change n • u.val = f x at hm
    exact ⟨n,by simpa using hm⟩
  choose c hc using hm
  obtain ⟨p,hp⟩ := hn
  have hne : u.val ≠ 0 := by
    intro hz
    exact hp ((hc p).symm.trans (by rw [hz,mul_zero]))
  let C : G →+ ℤ := {
    toFun := c
    map_zero' := mul_right_cancel₀ hne (by rw [hc,map_zero,zero_mul])
    map_add' := fun x y => mul_right_cancel₀ hne (by rw [hc,map_add,add_mul,hc,hc]) }
  obtain ⟨v,hv⟩ := u.property
  refine ⟨C,⟨v,?_⟩,?_⟩
  · change c v = 1
    exact mul_right_cancel₀ hne (by rw [hc,hv,one_mul])
  intro x
  change c x = 0 ↔ _
  rw [← hc x,mul_eq_zero,or_iff_left hne]

theorem axis_coordinate (hp : q P ≠ 0) :
    ∃ c : axis q P →+ ℤ, (∃ R, c R = 1) ∧ ∀ R, c R = 0 ↔ q R.val = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, q P i ≠ 0 := by
    by_contra! h
    exact hp (funext h)
  let f : axis q P →+ ℤ := {
    toFun := fun R => q R.val i
    map_zero' := by simp
    map_add' := by intros; simp }
  obtain ⟨c,hc,he⟩ := primitive f ⟨⟨P,self_axis q P⟩,hi⟩
  refine ⟨c,hc,fun R => (he R).trans ?_⟩
  change q R.val i = 0 ↔ _
  constructor
  · intro hz
    funext j
    apply mul_right_cancel₀ hi
    rw [R.property j i,hz,Pi.zero_apply,zero_mul,zero_mul]
  · intro h
    rw [h,Pi.zero_apply]

end BeyondBox.TwistProjection
