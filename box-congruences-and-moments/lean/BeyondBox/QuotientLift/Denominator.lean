module

public import BeyondBox.QuotientLift.Problem
public import BeyondBox.QuotientLift.IdealFamily
public import BeyondBox.QuotientLift.Ramification
public import BeyondBox.QuotientLift.FromBoxes

/-!
# Fields with the prescribed quotient
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open IntermediateField FieldProducts Filter OAI.NumberTheory.Vojta

variable {G J I : Type*} [Group G] [Group J]

namespace Problem

/-- One full specialization already supplies a fixed quotient field.
Hilbert irreducibility is only needed to supply such a point. -/
theorem of_full (proj : G →* J) (onto : Surjective proj) (e : (I → A5) ≃* proj.ker)
    (E : Inside) (hfin : FiniteDimensional ℚ E) (hG : HasGroup G E) :
    ∃ P : Problem G J I, P.proj = proj ∧ P.M ≤ E := by
  obtain ⟨hg,⟨θ⟩⟩ := hG
  let f := restrict E θ
  let q := proj.comp f
  have ho : Surjective q := onto.comp (restrict_surjective E θ)
  have hc : OpenKernel q := by
    filter_upwards [restrict_open E θ] with s hs
    change proj (restrict E θ s) = 1
    rw [hs,map_one]
  have h : Realization (MonoidHom.id J) q q := ⟨ho,hc,fun _ ↦ rfl⟩
  obtain ⟨hf,hg',_,φ,_⟩ := h.field
  have hk : f.ker ≤ q.ker := by
    intro s hs
    change proj (f s) = 1
    rw [MonoidHom.mem_ker.mp hs,map_one]
  exact ⟨⟨proj,onto,e,_,hf,hg',φ⟩,rfl,(fixedField_le hk).trans_eq (restrict_field E θ)⟩

variable [Finite G] [Finite I] [Nonempty I]
variable (P : Problem G J I) (R : Ramification G P.q)
variable (T : Places P.chart (R.arithmetic P.data.π) P.K)

/-- The denominator for the actual fixed-quotient subfields of the
chosen algebraic closure. The local actions are only required one ideal
at a time, independently in each orbit. -/
theorem lower (v : TruncatedHeightInequality)
    (B : ∀ u, OrbitBox (P.K u) (T.admissible u)) :
    FieldLower (fieldCount (IsFixed P.proj P.q)) (10 / (9 * (Nat.card G : ℝ)))
      (Nat.card P.Orbit - 1) := by
  let : Fintype P.Orbit := Fintype.ofFinite _
  let : Nonempty P.Orbit := ⟨P.chart.index (Classical.arbitrary I)⟩
  have hc := count_fields (R.arithmetic P.data.π) (fun _ _ ↦ rfl) (IsFixed P.proj P.q)
    (fun _ h ↦ h)
  rw [Nat.card_eq_fintype_card (α := P.Orbit)]
  exact fixed_quotient v P.onto_q P.open_q P.K T.admissible B T.family (fun _ _ ↦ rfl) _ hc

theorem all_lower (v : TruncatedHeightInequality)
    (B : ∀ u, OrbitBox (P.K u) (T.admissible u)) :
    FieldLower (fieldCount (HasGroup G)) (10 / (9 * (Nat.card G : ℝ)))
      (Nat.card P.Orbit - 1) := by
  obtain ⟨c,hc,h⟩ := P.lower R T v B
  exact ⟨c,hc,h.mono (fun X hX ↦ hX.trans (fieldCount_mono (fun _ h ↦ h.group) X))⟩

end Problem
end BeyondBox.QuotientLift
