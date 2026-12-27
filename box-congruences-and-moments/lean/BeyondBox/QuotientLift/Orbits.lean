module

public import BeyondBox.QuotientLift.Coordinates

/-!
# Orbit charts for a prescribed quotient
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

variable {G J I Γ U : Type*} [Group G] [Group J] [Group Γ]
variable {D : Coordinates G J I} {q : Γ →* J}

namespace Coordinates

/-- The joint action of the absolute Galois group on the simple factors. -/
def act (D : Coordinates G J I) (q : Γ →* J) : Γ →* Perm I :=
  D.action.comp q

lemma act_apply (s : Γ) (i : I) : D.act q s i = D.action (q s) i := rfl

lemma act_mul (s t : Γ) (i : I) :
    D.act q (s * t) i = D.act q s (D.act q t i) := by rw [map_mul, Perm.mul_apply]

lemma act_ker {s : Γ} (hs : q s = 1) (i : I) : D.act q s i = i := by
  rw [act_apply, hs, map_one, Perm.one_apply]

/-- Orbit setoid of the quotient, independent of the absolute Galois group. -/
def orbitRel (D : Coordinates G J I) : Setoid I where
  r i k := ∃ j, D.action j i = k
  iseqv := {
    refl := fun i ↦ ⟨1, by simp⟩
    symm := by
      rintro i k ⟨j, rfl⟩
      exact ⟨j⁻¹, by rw [← Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Perm.one_apply]⟩
    trans := by
      rintro i k l ⟨j, rfl⟩ ⟨j', rfl⟩
      exact ⟨j' * j, by rw [map_mul, Perm.mul_apply]⟩ }

abbrev Orbit (D : Coordinates G J I) := Quotient D.orbitRel

/-- Choices for one simultaneous induction over all quotient orbits. -/
structure Chart (D : Coordinates G J I) (q : Γ →* J) (U : Type*) where
  index : I → U
  base : U → I
  index_base : ∀ u, index (base u) = u
  fixed : ∀ s i, index (D.act q s i) = index i
  t : I → Γ
  trans : ∀ i, D.act q (t i) (base (index i)) = i
  norm : ∀ u, t (base u) = 1

/-- An orbit chart always exists. No splitting of `q` is used. -/
def chart (D : Coordinates G J I) (q : Γ →* J) (hq : Surjective q) :
    Chart D q D.Orbit := by
  let ix : I → D.Orbit := Quotient.mk D.orbitRel
  have he (i : I) : ∃ t : Γ, D.act q t (ix i).out = i ∧ ((ix i).out = i → t = 1) := by
    by_cases e : (ix i).out = i
    · exact ⟨1, by simp [e], fun _ ↦ rfl⟩
    obtain ⟨j, hj⟩ := Quotient.exact (show ix (ix i).out = ix i from (ix i).out_eq)
    obtain ⟨t, rfl⟩ := hq j
    exact ⟨t, hj, fun h ↦ (e h).elim⟩
  refine ⟨ix, Quotient.out, fun u ↦ u.out_eq, fun s i ↦ (Quotient.sound
    (show D.orbitRel.r i (D.act q s i) from ⟨q s, rfl⟩)).symm, fun i ↦ (he i).choose,
    fun i ↦ (he i).choose_spec.1, ?_⟩
  intro u
  exact (he u.out).choose_spec.2 (congrArg Quotient.out u.out_eq)

end Coordinates

namespace Coordinates.Chart

variable (C : D.Chart q U)

/-- The stabilizer of the chosen factor. -/
def stabilizer (u : U) : Subgroup Γ where
  carrier := {s | D.act q s (C.base u) = C.base u}
  one_mem' := by simp
  mul_mem' := by
    intro s t hs ht
    change D.act q s (C.base u) = C.base u at hs
    change D.act q t (C.base u) = C.base u at ht
    change D.act q (s * t) (C.base u) = C.base u
    rw [act_mul, ht, hs]
  inv_mem' := by
    intro s hs
    change D.act q s (C.base u) = C.base u at hs
    change D.act q s⁻¹ (C.base u) = C.base u
    calc
      _ = D.act q s⁻¹ (D.act q s (C.base u)) := congrArg _ hs.symm
      _ = _ := by rw [← act_mul, inv_mul_cancel, map_one, Perm.one_apply]

def back (s : Γ) (i : I) : Γ := (C.t (D.act q s i))⁻¹ * (s * C.t i)

lemma back_mem (s : Γ) (i : I) : C.back s i ∈ C.stabilizer (C.index i) := by
  change D.act q (C.back s i) (C.base (C.index i)) = C.base (C.index i)
  rw [back, act_mul, act_mul, C.trans]
  have e := C.trans (D.act q s i)
  rw [C.fixed] at e
  exact (congrArg (D.act q (C.t (D.act q s i))⁻¹) e.symm).trans
    (by rw [← act_mul, inv_mul_cancel, map_one, Perm.one_apply])

lemma back_mul (s t : Γ) (i : I) :
    C.back (s * t) i = C.back s (D.act q t i) * C.back t i := by
  simp only [back, act_mul, mul_assoc, mul_inv_cancel_left]

lemma back_base (u : U) (s : Γ) (hs : s ∈ C.stabilizer u) :
    C.back s (C.base u) = s := by
  change D.act q s (C.base u) = C.base u at hs
  rw [back, hs, C.norm, mul_one, inv_one, one_mul]

end Coordinates.Chart
end BeyondBox.QuotientLift
