module

public import BeyondBox.QuotientLift.Orbits

/-!
# Induction with prescribed signs and recovery by restriction
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

variable {G J I Γ U : Type*} [Group G] [Group J] [Group Γ]
variable {D : Coordinates G J I} {q : Γ →* J}

namespace Coordinates.Chart

/-- Root actions on the stabilizer fields with the prescribed signs. -/
structure Roots (C : D.Chart q U) where
  ρ : ∀ u, C.stabilizer u →* FivePerm
  sign : ∀ u s, Perm.sign (ρ u s) = D.χ (q s) (C.base u)

variable (C : D.Chart q U)

/-- Fixed relabelling, whose sign is the original transport character. -/
def label (i : I) : FivePerm :=
  if C.t i = 1 then 1 else D.p (surjInv D.onto (q (C.t i))) (C.base (C.index i))

lemma sign_label (i : I) :
    Perm.sign (C.label i) = D.χ (q (C.t i)) (C.base (C.index i)) := by
  unfold label
  split
  · next h => simp [h]
  · rfl

@[simp] lemma label_base (u : U) : C.label (C.base u) = 1 := by simp [label, C.norm]

namespace Roots

variable {C} (R : C.Roots)

/-- Total extension for convenient transport across equalities of orbit indices. -/
def atStab (u : U) (s : Γ) : FivePerm :=
  if h : s ∈ C.stabilizer u then R.ρ u ⟨s,h⟩ else 1

lemma atStab_apply (u : U) (s : Γ) (h : s ∈ C.stabilizer u) :
    R.atStab u s = R.ρ u ⟨s,h⟩ := dite_eq_left h

lemma atStab_mul (u : U) (s t : Γ) (hs : s ∈ C.stabilizer u) (ht : t ∈ C.stabilizer u) :
    R.atStab u (s*t) = R.atStab u s * R.atStab u t := by
  rw [R.atStab_apply u _ ((C.stabilizer u).mul_mem hs ht), R.atStab_apply u _ hs,
    R.atStab_apply u _ ht]
  exact map_mul (R.ρ u) ⟨s,hs⟩ ⟨t,ht⟩

def raw (s : Γ) (i : I) := R.atStab (C.index i) (C.back s i)

lemma raw_mul (s t : Γ) (i : I) :
    R.raw (s*t) i = R.raw s (D.act q t i) * R.raw t i := by
  have hs := C.back_mem s (D.act q t i)
  rw [C.fixed] at hs
  rw [raw, raw, raw, C.back_mul, C.fixed, R.atStab_mul _ _ _ hs (C.back_mem t i)]

def transport (s : Γ) (i : I) :=
  C.label (D.act q s i) * R.raw s i * (C.label i)⁻¹

lemma transport_mul (s t : Γ) (i : I) :
    R.transport (s*t) i = R.transport s (D.act q t i) * R.transport t i := by
  simp only [transport, act_mul, R.raw_mul, mul_assoc, inv_mul_cancel_left]

lemma transport_sign (s : Γ) (i : I) :
    Perm.sign (R.transport s i) = D.χ (q s) i := by
  have e : C.t (D.act q s i) * C.back s i = s * C.t i := mul_inv_cancel_left _ _
  have k := congrArg (fun x ↦ D.χ (q x) (C.base (C.index i))) e
  rw [map_mul, map_mul, D.χ_mul, D.χ_mul] at k
  have hv : D.action (q (C.back s i)) (C.base (C.index i)) = C.base (C.index i) :=
    C.back_mem s i
  rw [hv, show D.action (q (C.t i)) (C.base (C.index i)) = i from C.trans i] at k
  rw [transport, map_mul, map_inv, map_mul, C.sign_label, C.sign_label, C.fixed, raw,
    R.atStab_apply _ _ (C.back_mem s i), R.sign]
  exact (show _ * _ * _⁻¹ = _ from (congrArg (· * (D.χ (q (C.t i))
    (C.base (C.index i)))⁻¹) k).trans (mul_inv_cancel_right _ _))

def value (s : Γ) := (D.pullback (q s) (R.transport s) (R.transport_sign s)).choose

lemma value_spec (s : Γ) : D.π (R.value s) = q s ∧ ∀ i, D.p (R.value s) i = R.transport s i :=
  (D.pullback (q s) (R.transport s) (R.transport_sign s)).choose_spec.1

/-- The lifted homomorphism on all orbits. -/
def lift : Γ →* G := MonoidHom.mk' R.value fun s t ↦ by
  apply D.ext
  · rw [map_mul D.π, (R.value_spec _).1, (R.value_spec _).1, (R.value_spec _).1, map_mul]
  · intro i
    rw [D.mul, (R.value_spec _).1, (R.value_spec _).2, (R.value_spec _).2, (R.value_spec _).2]
    exact R.transport_mul _ _ _

@[simp] lemma proj_lift (s : Γ) : D.π (R.lift s) = q s := (R.value_spec s).1

lemma p_lift (s : Γ) (i : I) : D.p (R.lift s) i = R.transport s i :=
  (R.value_spec s).2 i

/-- Restriction at the distinguished factor recovers the original root action. -/
theorem recover (u : U) (s : C.stabilizer u) :
    D.p (R.lift s) (C.base u) = R.ρ u s := by
  have hs : D.act q s (C.base u) = C.base u := s.property
  rw [R.p_lift, transport, hs, C.label_base, inv_one, mul_one, one_mul, raw,
    C.back_base _ _ s.property, C.index_base, R.atStab_apply _ _ s.property]

end Roots
end Coordinates.Chart
end BeyondBox.QuotientLift
