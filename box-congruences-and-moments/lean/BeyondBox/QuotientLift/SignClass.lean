module

public import BeyondBox.QuotientLift.Problem

/-!
# The character in the discriminant sign formula
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open IntermediateField

variable {G J I U : Type*} [Group G] [Group J] {q : ΓQ →* J}
variable {D : Coordinates G J I}

/-- A square root with the required character, used to descend the twist. -/
structure SignClass (C : D.Chart q U) (u : U) where
  α : Qbar
  nz : α ≠ 0
  field : α ∈ fixedField q.ker
  square : α ^ 2 ∈ C.orbitField u
  character : ∀ t ∈ C.stabilizer u, t α = if C.signAt u t = 1 then α else -α

namespace SignClass

variable {C : D.Chart q U} {u : U}

/-- No character or square class needs to be supplied as an extra hypothesis. -/
theorem exists_class (C : D.Chart q U) (u : U) (hq : OpenKernel q) :
    Nonempty (SignClass C u) := by
  obtain ⟨a,ha,hbase,hs,hc⟩ := C.square_root u hq
  exact ⟨⟨a,ha,hbase,hs,hc⟩⟩

lemma fixed {x : Qbar} (hx : x ∈ C.orbitField u) (σ : C.stabilizer u) :
    σ.val.toAlgHom.toRingHom x = x :=
  (mem_fixedField_iff _ _).mp hx _ σ.property

lemma sign (d : SignClass C u) (σ : C.stabilizer u) (π : FivePerm)
    (h : σ.val d.α = (Perm.sign π : ℤ) * d.α) :
    Perm.sign π = D.χ (q σ.val) (C.base u) := by
  apply Units.ext
  apply Int.cast_injective (α := Qbar)
  apply mul_right_cancel₀ d.nz
  change ((Perm.sign π : ℤ) : Qbar) * d.α = ((C.signAt u σ.val : ℤ) : Qbar) * d.α
  rw [← h]
  have he := d.character σ.val σ.property
  by_cases h₁ : C.signAt u σ.val = 1
  · simpa [h₁] using he
  · rw [ite_eq_right h₁] at he
    rw [(Int.units_eq_one_or _).resolve_left h₁]
    simpa using he

end SignClass

namespace Problem

variable [Finite I] (P : Problem G J I)

/-- The inclusion of the stabilizer field in the common algebraic closure. -/
def embed (u : P.Orbit) : P.K u →+* Qbar := (P.chart.orbitField u).val.toRingHom

lemma embed_mem (u : P.Orbit) (x : P.K u) : P.embed u x ∈ P.chart.orbitField u := by
  change (x : P.chart.orbitField u).val ∈ P.chart.orbitField u
  exact (x : P.chart.orbitField u).property

def signClass (u : P.Orbit) : SignClass P.chart u :=
  Classical.choice (SignClass.exists_class P.chart u P.open_q)

end Problem
end BeyondBox.QuotientLift
