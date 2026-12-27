module

public import BeyondBox.FieldProducts.Orbit
public import BeyondBox.FieldProducts.Joint
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Induction along a permuting quotient
-/

@[expose] public section

noncomputable section

open Function SemidirectProduct Finset
open scoped Classical

namespace BeyondBox.FieldProducts


variable {Ω J S : Type*} [Group J] [MulAction J Ω] [Group S]

/-- Representatives and transports in the different orbits of the top group. -/
structure Chart (Ω : Type*) {J : Type*} [Group J] [MulAction J Ω] (q : Absolute →* J) where
  base : Ω → Ω
  t : Ω → Absolute
  moved : ∀ i, q (t i) • base i = i
  stable : ∀ g : J, ∀ i, base (g • i) = base i

namespace Chart

variable {q : Absolute →* J} (C : Chart Ω q)

def stab (i : Ω) := (MulAction.stabilizer J i).comap q

def back (γ : Absolute) (i : Ω) := (C.t i)⁻¹ * γ * C.t ((q γ)⁻¹ • i)

theorem back_mem (γ : Absolute) (i : Ω) : C.back γ i ∈ stab (q := q) (C.base i) := by
  change q (C.back γ i) • C.base i = C.base i
  have ht := C.moved ((q γ)⁻¹ • i)
  rw [C.stable] at ht
  rw [back, map_mul, map_mul, map_inv, mul_smul, ht, mul_smul, smul_inv_smul,
    inv_smul_eq_iff, C.moved]

theorem back_mul (γ δ : Absolute) (i : Ω) :
    C.back (γ * δ) i = C.back γ i * C.back δ ((q γ)⁻¹ • i) := by
  simp only [back, map_mul, mul_inv_rev, mul_smul]
  group

/-- The root action per representative. Values away from the
representatives need never be inspected. -/
abbrev Actions (Ω S : Type*) {J : Type*} [Group J] [MulAction J Ω] [Group S]
    (q : Absolute →* J) := ∀ i : Ω, stab (q := q) i →* S

variable (R : Actions Ω S q)

def entry (i : Ω) (γ : Absolute) : S :=
  if h : γ ∈ stab (q := q) i then R i ⟨γ, h⟩ else 1

theorem entry_mul (i : Ω) (γ δ : Absolute) (hγ : γ ∈ stab (q := q) i)
    (hδ : δ ∈ stab (q := q) i) :
    entry R i (γ * δ) = entry R i γ * entry R i δ := by
  rw [entry, dite_eq_left ((stab (q := q) i).mul_mem hγ hδ), entry, dite_eq_left hγ,
    entry, dite_eq_left hδ]
  exact map_mul (R i) ⟨γ, hγ⟩ ⟨δ, hδ⟩

/-- The coset formula in the semidirect product convention. -/
def induce : Absolute →* Permuted Ω S J :=
  MonoidHom.mk' (fun γ ↦ ⟨fun i ↦ entry R (C.base i) (C.back γ i), q γ⟩) fun γ δ ↦ by
    apply SemidirectProduct.ext
    · funext i
      change entry R (C.base i) (C.back (γ * δ) i) =
        entry R (C.base i) (C.back γ i) *
          entry R (C.base ((q γ)⁻¹ • i)) (C.back δ ((q γ)⁻¹ • i))
      have hd := C.back_mem δ ((q γ)⁻¹ • i)
      rw [C.stable] at hd
      rw [C.back_mul, C.stable, entry_mul R _ _ _ (C.back_mem γ i) hd]
    · exact map_mul q γ δ

theorem induce_top (γ : Absolute) : (C.induce R γ).right = q γ := rfl

theorem induce_split {γ : Absolute} (hγ : q γ = 1) (i : Ω) :
    (C.induce R γ).left i = entry R (C.base i) ((C.t i)⁻¹ * γ * C.t i) := by
  change entry R (C.base i) (C.back γ i) = _
  simp [back, hγ]

variable [Fintype Ω]

theorem induced_open (hq : IsOpen (q.ker : Set Absolute))
    (hr : ∀ i, ∃ U : Set Absolute, IsOpen U ∧ 1 ∈ U ∧ ∀ γ ∈ U, entry R i γ = 1) :
    IsOpen ((C.induce R).ker : Set Absolute) := by
  choose U hu hone ht using hr
  let V (i : Ω) := (fun γ : Absolute ↦ (C.t i)⁻¹ * γ * C.t i) ⁻¹' U (C.base i)
  have hv (i) : IsOpen (V i) :=
    (hu _).preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hm : (1 : Absolute) ∈ (q.ker : Set Absolute) ∩ ⋂ i, V i := by
    refine ⟨q.ker.one_mem, Set.mem_iInter.mpr fun i ↦ ?_⟩
    simpa [V] using hone (C.base i)
  apply Subgroup.isOpen_of_mem_nhds
  refine Filter.mem_of_superset ((hq.inter (isOpen_iInter_of_finite hv)).mem_nhds hm) ?_
  rintro γ ⟨hγ, hd⟩
  have hqγ := MonoidHom.mem_ker.mp hγ
  apply MonoidHom.mem_ker.mpr
  apply SemidirectProduct.ext
  · funext i
    rw [C.induce_split R hqγ]
    exact ht _ _ (Set.mem_iInter.mp hd i)
  · exact hqγ

def reps : Finset Ω := univ.image C.base

theorem cover (i : Ω) : ∃ j ∈ C.reps, ∃ g : J, g • j = i :=
  ⟨C.base i, mem_image_of_mem _ (mem_univ _), _, C.moved i⟩

variable [DecidableEq Ω]

/-- At a prime split in the quotient the Frobenius elements can be tested
directly on the transported integral polynomials. -/
def Tests : Prop :=
  ∀ j ∈ C.reps, ∀ s : S, ∃ t : S, ∃ γ : Absolute, q γ = 1 ∧
    ∀ i, entry R (C.base i) ((C.t i)⁻¹ * γ * C.t i) =
      Pi.mulSingle (M := fun _ : Ω ↦ S) j (t⁻¹ * s * t) i

theorem single_tests (h : C.Tests R) (j : Ω) (hj : j ∈ C.reps) (s : S) :
    ∃ t : S, inl (Pi.mulSingle j (t⁻¹ * s * t)) ∈ (C.induce R).range := by
  obtain ⟨t, γ, hγ, hi⟩ := h j hj s
  refine ⟨t, γ, ?_⟩
  apply SemidirectProduct.ext
  · funext i
    rw [C.induce_split R hγ]
    exact hi i
  · exact hγ

end Chart

end BeyondBox.FieldProducts
