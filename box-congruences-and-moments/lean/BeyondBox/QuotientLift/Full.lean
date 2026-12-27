module

public import BeyondBox.QuotientLift.Induce
public import BeyondBox.QuotientLift.Factors
public import BeyondBox.Icosahedron.Recognition

/-!
# Single-coordinate Frobenius tests imply surjectivity
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

variable {G J I Γ U : Type*} [Group G] [Group J] [Group Γ]
variable {D : Coordinates G J I} {q : Γ →* J}

namespace Coordinates.Chart.Roots

variable {C : D.Chart q U} (R : C.Roots)

/-- Frobenius tests at split primes before induction. The requested support
condition includes every other coordinate, across different orbits as well. -/
def Test (u : U) (n : ℕ) : Prop := ∃ s : Γ, q s = 1 ∧
    orderOf (R.raw s (C.base u)) = n ∧ ∀ i, i ≠ C.base u → R.raw s i = 1

lemma p_mul (s t : Γ) (i : I) :
    D.p (R.lift (s*t)) i = D.p (R.lift s) (D.act q t i) * D.p (R.lift t) i := by
  rw [map_mul, D.mul, R.proj_lift]
  rfl

/-- The subgroup supported at a single coordinate. -/
def supported (i : I) : Subgroup FivePerm where
  carrier := {x | ∃ s : Γ, q s = 1 ∧ D.p (R.lift s) i = x ∧
    ∀ k, k ≠ i → D.p (R.lift s) k = 1}
  one_mem' := ⟨1, map_one q, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨s, hs, rfl, fs⟩ ⟨t, ht, rfl, ft⟩
    refine ⟨s * t, by rw [map_mul, hs, ht, mul_one], ?_, fun k hk ↦ ?_⟩
    · rw [R.p_mul, act_ker ht]
    · rw [R.p_mul, act_ker ht, fs _ hk, ft _ hk, one_mul]
  inv_mem' := by
    rintro _ ⟨s, hs, rfl, fs⟩
    have e (k : I) : D.p (R.lift s⁻¹) k = (D.p (R.lift s) k)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      have h := R.p_mul s⁻¹ s k
      simpa [act_ker hs] using h.symm
    exact ⟨s⁻¹, by rw [map_inv, hs, inv_one], e i, fun k hk ↦ by rw [e, fs k hk, inv_one]⟩

lemma supported_le (i : I) : R.supported i ≤ A5 := by
  rintro x ⟨s, hs, rfl, -⟩
  rw [Perm.mem_alternatingGroup, D.sign_p, R.proj_lift, hs, D.χ_one]

lemma p_conj (s t : Γ) (hs : q s = 1) (i : I) :
    SemiconjBy (D.p (R.lift t) i) (D.p (R.lift s) i)
      (D.p (R.lift (t * s * t⁻¹)) (D.act q t i)) := by
  have e := R.p_mul (t * s * t⁻¹) t i
  rw [inv_mul_cancel_right, R.p_mul, act_ker hs] at e
  exact e

lemma test_at {n : ℕ} (i : I) (h : R.Test (C.index i) n) :
    ∃ x ∈ R.supported i, orderOf x = n := by
  obtain ⟨s, hs, hn, hf⟩ := h
  let t := C.t i
  have ht : D.act q t (C.base (C.index i)) = i := C.trans i
  have hin : q (t * s * t⁻¹) = 1 := by rw [map_mul, map_mul, map_inv, hs, mul_one,
    mul_inv_cancel]
  refine ⟨_, ⟨_, hin, rfl, ?_⟩, ?_⟩
  · intro k hk
    obtain ⟨l, rfl⟩ := (D.act q t).surjective k
    have hl : l ≠ C.base (C.index i) := fun he ↦ hk ((congrArg _ he).trans ht)
    have hf' : D.p (R.lift s) l = 1 := by
      rw [R.p_lift, transport, act_ker hs, hf _ hl, mul_one, mul_inv_cancel]
    have he := R.p_conj s t hs l
    unfold SemiconjBy at he
    rw [hf', mul_one] at he
    exact (mul_right_cancel (he.symm.trans (one_mul _).symm))
  · have he := R.p_conj s t hs (C.base (C.index i))
    rw [ht] at he
    rw [← he.orderOf_eq, R.p_lift, transport, act_ker hs, C.label_base, inv_one, mul_one,
      one_mul, hn]

/-- Two tests per orbit suffice for the full kernel, even if two quotient
orbits have the same size and permutation action. -/
lemma supported_eq (h3 : ∀ u, R.Test u 3) (h5 : ∀ u, R.Test u 5) (i : I) :
    R.supported i = A5 := by
  exact le_antisymm (R.supported_le i) (Icosahedron.alternatingGroup_le_of_orders _
    (R.test_at i (h3 _)) (R.test_at i (h5 _)))

lemma kernel_in_range [Finite I] (h3 : ∀ u, R.Test u 3) (h5 : ∀ u, R.Test u 5)
    (f : I → A5) : D.inc f ∈ R.lift.range := by
  refine by_coordinates (P := fun a ↦ D.inc a ∈ R.lift.range)
    (by rw [map_one]; exact R.lift.range.one_mem)
    (fun a b ha hb ↦ by rw [map_mul]; exact R.lift.range.mul_mem ha hb) ?_ f
  intro i x
  have hx : (x : FivePerm) ∈ R.supported i := by
    rw [R.supported_eq h3 h5 i]
    exact x.property
  obtain ⟨s, hs, hp, hf⟩ := hx
  refine ⟨s, D.ext _ _ (by rw [R.proj_lift, hs, D.proj_inc]) (fun j ↦ ?_)⟩
  rw [D.p_inc]
  by_cases e : j = i
  · subst j
    simpa using hp
  · rw [hf _ e, Pi.mulSingle_eq_of_ne e, Subgroup.coe_one]

theorem surjective [Finite I] (hq : Surjective q)
    (h3 : ∀ u, R.Test u 3) (h5 : ∀ u, R.Test u 5) : Surjective R.lift := by
  intro g
  obtain ⟨s, hs⟩ := hq (D.π g)
  obtain ⟨x, hx⟩ := D.exists_right (R.lift s) g ((R.proj_lift _).trans hs)
  obtain ⟨t, ht⟩ := R.kernel_in_range h3 h5 x
  exact ⟨s * t, by rw [map_mul, ht, hx]⟩

end Coordinates.Chart.Roots
end BeyondBox.QuotientLift
