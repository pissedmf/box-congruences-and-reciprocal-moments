module

public import BeyondBox.QuotientLift.Fields
public import BeyondBox.QuotientLift.Marking

/-!
# Restricting the absolute Galois action to the prescribed quotient
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open IntermediateField InfiniteGalois Topology

variable {G J : Type*} [Group G] [Group J]

lemma recover_subgroup (H : Subgroup ΓQ) (ho : IsOpen (H : Set ΓQ)) :
    (fixedField H).fixingSubgroup = H := by
  have := closure_galois
  exact fixingSubgroup_fixedField (⟨H,H.isClosed_of_isOpen ho⟩ : ClosedSubgroup ΓQ)

lemma kernel_open {f : ΓQ →* G} (h : OpenKernel f) : IsOpen (f.ker : Set ΓQ) :=
  f.ker.isOpen_of_mem_nhds (g := 1) h


lemma finite_of_open (H : Subgroup ΓQ) (ho : IsOpen (H : Set ΓQ)) :
    FiniteDimensional ℚ (fixedField H) := by
  have := closure_galois
  rw [← isOpen_iff_finite, recover_subgroup H ho]
  exact ho

/-- The quotient map obtained from a given finite Galois field with a marking. -/
def restrict (M : Inside) [IsGalois ℚ M] (e : Gal(M/ℚ) ≃* J) : ΓQ →* J :=
  e.toMonoidHom.comp (AlgEquiv.restrictNormalHom M)

variable (M : Inside) [IsGalois ℚ M] (e : Gal(M/ℚ) ≃* J)

lemma restrict_surjective : Surjective (restrict M e) := by
  have := closure_galois
  exact e.surjective.comp (AlgEquiv.restrictNormalHom_surjective Qbar)

lemma restrict_ker : (restrict M e).ker = M.fixingSubgroup := by
  rw [← M.restrictNormalHom_ker]
  ext s
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  change e (AlgEquiv.restrictNormalHom M s) = 1 ↔ _
  rw [← map_one e, e.injective.eq_iff]

lemma restrict_open [FiniteDimensional ℚ M] : OpenKernel (restrict M e) := by
  have := closure_galois
  have ho : IsOpen ((restrict M e).ker : Set ΓQ) := by
    rw [restrict_ker]
    exact (isOpen_iff_finite M).mpr inferInstance
  exact ho.mem_nhds (Subgroup.one_mem _)

lemma restrict_field : fixedField (restrict M e).ker = M := by
  have := closure_galois
  rw [restrict_ker, fixedField_fixingSubgroup]
end BeyondBox.QuotientLift
