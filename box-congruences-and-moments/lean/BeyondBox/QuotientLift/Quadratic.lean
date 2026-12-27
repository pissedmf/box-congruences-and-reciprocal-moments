module

public import BeyondBox.QuotientLift.Base
public import Mathlib.Algebra.Ring.Int.Units

/-!
# The quadratic class attached to an orbit
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open IntermediateField

variable {G J I U : Type*} [Group G] [Group J] {q : ΓQ →* J}
variable {D : Coordinates G J I}

namespace Coordinates.Chart

variable (C : D.Chart q U) (u : U)

def orbitField : Inside := fixedField (C.stabilizer u)

lemma stabilizer_contains : q.ker ≤ C.stabilizer u :=
  fun _ hs ↦ act_ker (MonoidHom.mem_ker.mp hs) _

lemma orbitField_le : C.orbitField u ≤ fixedField q.ker :=
  fixedField_le (C.stabilizer_contains u)

lemma orbitField_finite (hq : OpenKernel q) : FiniteDimensional ℚ (C.orbitField u) :=
  finite_of_open _ (Subgroup.isOpen_mono (C.stabilizer_contains u) (kernel_open hq))

def signAt (s : ΓQ) : ℤˣ := D.χ (q s) (C.base u)

@[simp] lemma signAt_one : C.signAt u 1 = 1 := by simp [signAt]

lemma signAt_mul (s t : ΓQ) (ht : t ∈ C.stabilizer u) :
    C.signAt u (s*t) = C.signAt u s * C.signAt u t := by
  change D.action (q t) (C.base u) = C.base u at ht
  rw [signAt, signAt, signAt, map_mul, D.χ_mul, ht]

def evenStabilizer : Subgroup ΓQ where
  carrier := {s | s ∈ C.stabilizer u ∧ C.signAt u s = 1}
  one_mem' := ⟨(C.stabilizer u).one_mem, C.signAt_one u⟩
  mul_mem' := fun {s t} hs ht ↦ ⟨(C.stabilizer u).mul_mem hs.1 ht.1, by
    rw [C.signAt_mul _ _ _ ht.1, hs.2, ht.2, one_mul]⟩
  inv_mem' := by
    intro s hs
    refine ⟨(C.stabilizer u).inv_mem hs.1, ?_⟩
    have h := C.signAt_mul u s⁻¹ s hs.1
    rw [inv_mul_cancel, signAt_one, hs.2, mul_one] at h
    exact h.symm

lemma even_contains : q.ker ≤ C.evenStabilizer u := by
  intro s hs
  exact ⟨C.stabilizer_contains u hs, by rw [signAt, MonoidHom.mem_ker.mp hs, D.χ_one]⟩

lemma orbit_eq {a : Qbar} (ha : a ∈ fixedField (C.evenStabilizer u))
    {s t : ΓQ} (hs : s ∈ C.stabilizer u) (ht : t ∈ C.stabilizer u)
    (h : C.signAt u s = C.signAt u t) : s a = t a := by
  have he : t⁻¹ * s ∈ C.evenStabilizer u := by
    refine ⟨(C.stabilizer u).mul_mem ((C.stabilizer u).inv_mem ht) hs, ?_⟩
    rw [signAt_mul _ _ _ _ hs, h, ← C.signAt_mul _ _ _ ht, inv_mul_cancel, signAt_one]
  have hfix := (mem_fixedField_iff _ _).mp ha _ he
  calc
    _ = (t * (t⁻¹ * s)) a := by rw [mul_inv_cancel_left]
    _ = t a := congrArg t hfix

/-- A nonzero element of the fixed quotient field with the prescribed
quadratic character. Its square belongs to the stabilizer field. -/
theorem square_root (hq : OpenKernel q) :
    ∃ α : Qbar, α ≠ 0 ∧ α ∈ fixedField q.ker ∧ α^2 ∈ C.orbitField u ∧
      ∀ t ∈ C.stabilizer u, t α = if C.signAt u t = 1 then α else -α := by
  by_cases h : ∀ s ∈ C.stabilizer u, C.signAt u s = 1
  · exact ⟨1, one_ne_zero, one_mem _, by simp, fun t ht ↦ by simp [h t ht]⟩
  push Not at h
  obtain ⟨s,hs,hs'⟩ := h
  have hn : s ∉ (fixedField (C.evenStabilizer u)).fixingSubgroup := by
    rw [recover_subgroup _ (Subgroup.isOpen_mono (C.even_contains u) (kernel_open hq))]
    exact fun he ↦ hs' he.2
  rw [IntermediateField.mem_fixingSubgroup_iff] at hn
  push Not at hn
  obtain ⟨a,ha,hsa⟩ := hn
  have hneg := (Int.units_eq_one_or _).resolve_left hs'
  let α := a - s a
  have he (t : ΓQ) (ht : t ∈ C.stabilizer u) :
      t α = if C.signAt u t = 1 then α else -α := by
    have hts := (C.stabilizer u).mul_mem ht hs
    unfold α
    rw [map_sub, ← AlgEquiv.mul_apply]
    split
    · next h₁ =>
      rw [C.orbit_eq u ha ht (Subgroup.one_mem _) (by rw [h₁, signAt_one]),
          C.orbit_eq u ha hts hs (by rw [C.signAt_mul _ _ _ hs, h₁, one_mul]),
          AlgEquiv.one_apply]
    · next h₁ =>
      have h₂ := (Int.units_eq_one_or _).resolve_left h₁
      rw [C.orbit_eq u ha ht hs (h₂.trans hneg.symm),
          C.orbit_eq u ha hts (Subgroup.one_mem _) (by
            rw [C.signAt_mul _ _ _ hs, h₂, hneg, signAt_one, neg_mul_neg, one_mul]),
          neg_sub, AlgEquiv.one_apply]
  refine ⟨α, sub_ne_zero.mpr hsa.symm, ?_, ?_, he⟩
  · apply (mem_fixedField_iff _ _).mpr
    intro t ht
    rw [he t (C.stabilizer_contains u ht), ite_eq_left (C.even_contains u ht).2]
  · apply (mem_fixedField_iff _ _).mpr
    intro t ht
    rw [map_pow, he t ht]
    split <;> simp

end Coordinates.Chart
end BeyondBox.QuotientLift
