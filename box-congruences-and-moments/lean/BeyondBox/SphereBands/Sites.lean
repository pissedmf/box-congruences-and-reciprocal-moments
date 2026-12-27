module

public import BeyondBox.SphereBands.Transform
public import BeyondBox.SphereBands.Incidence

/-!
# The local discrepancy theorem for regular spherical coordinates
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.SphereBands


namespace LocalFrame

variable {R K : Type*} [CommRing R] [Field K] {n k t e f : ℕ} {L : LocalFrame R K n}

namespace Rows

variable (A : Rows L k t)

def siteSlot (p : Fin k × Fin t) := A.slot (p.2.succ, some p.1)

def projected := univ.image A.siteSlot

theorem projected_card : A.projected.card = k*t := by
  have hi : Function.Injective A.siteSlot := by
    rintro ⟨i,j⟩ ⟨l,r⟩ he
    simp only [siteSlot, Function.Embedding.apply_eq_iff_eq, Prod.mk.injEq, Fin.succ_inj,
      Option.some.injEq] at he
    exact Prod.ext he.2 he.1
  rw [projected, card_image_of_injective _ hi]
  simp

def base (i : Fin n) : Fin n :=
  match A.tag i with
  | some (_, b) => A.slot (0,b)
  | none => i

theorem base_siteSlot (p : Fin k × Fin t) :
    A.base (A.siteSlot p) = A.slot (0, some p.1) := by simp [base, siteSlot]

theorem base_disjoint (i : Fin n) (h : i ∈ A.projected) : A.base i ∉ A.projected := by
  obtain ⟨p, _, rfl⟩ := mem_image.mp h
  rw [A.base_siteSlot]
  simp [projected, siteSlot]

theorem auxiliary (i : Fin n) :
    L.Auxiliary (A.mat univ i) := by
  cases h : A.tag i with
  | none =>
    rw [A.at_param _ h]
    exact .inl ⟨A.param i, fun _ => rfl⟩
  | some p =>
    obtain ⟨j, b⟩ := p
    have he := A.slot_tag h
    rw [← he, A.at_slot]
    cases b with
    | none => simpa [Disk.row] using (A.disk j).row_free
    | some a =>
      simp [Disk.row]
      exact .inl ⟨(A.disk j).y a, fun _ => rfl⟩

end Rows

/-- Input in regular coordinates before the volume-form changes.
The parameter t counts sites beyond the distinguished first one.
The entries of D and c vary over the base. -/
structure Sites (L : LocalFrame R K n) (k t e f : ℕ) where
  rows : Rows L k t
  normal : Fin k → Fin (k+2) → R
  x : Fin (t+1) → Fin (k+2) → R
  D : Matrix (Fin k) (Fin k) R
  c : R
  projection : ∀ i j, (rows.disk i).y j =
    rotate D c (fun p b => ∑ l, normal b l * x p l) i j
  order : ∀ (i : Fin t) j, L.s^e ∣ incidence normal x i.succ 0 j
  unit : Rˣ
  regular : (rows.mat ∅).det = L.ι (L.s^f * unit)

namespace Sites

variable (C : Sites L k t e f)

theorem differences (i : Fin n) (hi : i ∈ C.rows.projected) :
    L.Difference e (C.rows.mat univ i - C.rows.mat univ (C.rows.base i)) := by
  obtain ⟨p, _, rfl⟩ := mem_image.mp hi
  rw [Rows.base_siteSlot, Rows.siteSlot, Rows.at_slot, Rows.at_slot]
  simp [Disk.row, C.projection]
  apply projected_row
  · intro l
    rw [← incidence_eq]
    exact C.order p.2 l
  intro j x z
  exact (AddMonoidHom.mk' (L.D j) (C.rows.add j)).map_sub x z

def spherical [IsDomain R] : Spherical L (k*t) e f where
  A := C.rows.mat ∅
  B := C.rows.mat univ
  initial := C.rows.adapt univ
  u := C.unit
  jac := C.regular
  rows := C.rows.projected
  count := C.rows.projected_card
  base := C.rows.base
  disjoint := C.rows.base_disjoint
  diff := C.differences
  aux i _ := C.rows.auxiliary i

/-- No order hypothesis on the transformed determinant occurs in this
form of the discrepancy lemma. -/
theorem jacobian [IsDomain R] (C : Sites L k t e f) : k*t*e ≤ f+1 := by
  obtain ⟨B⟩ := C.spherical.chart
  exact B.order

end Sites

end LocalFrame

end BeyondBox.SphereBands
