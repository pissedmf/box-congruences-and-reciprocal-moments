module

public import BeyondBox.SphereBands.Disk

/-!
# Performing the local volume-form replacements at every tangency
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.SphereBands


namespace LocalFrame.Rows

variable {R K : Type*} [CommRing R] [Field K] {n k t : ℕ} {L : LocalFrame R K n}
    (A : Rows L k t) {S : Finset (Fin (t+1))} {i : Fin (t+1)} {a : Fin k}

theorem regular_mat (h : (A.disk i).pivot = none) :
    A.mat (insert i S) = A.mat S := by
  apply Matrix.ext
  intro j v
  by_cases he : ∃ b, j = A.slot (i,b)
  · obtain ⟨b, rfl⟩ := he
    rw [at_slot, at_slot]
    cases b <;> simp [Disk.row, h]
  rw [A.at_other j (not_exists.mp he)]

theorem critical_mat (h : (A.disk i).pivot = some a) :
    A.mat (insert i S) =
      ((A.mat S).updateRow (A.slot (i,some a)) (L.grad ((A.disk i).y a))).updateRow
        (A.slot (i,none)) ((L.ι (A.disk i).u)⁻¹ • L.grad (A.disk i).u) := by
  apply Matrix.ext
  intro j v
  by_cases he : ∃ b, j = A.slot (i,b)
  · obtain ⟨b, rfl⟩ := he
    cases b with
    | none => rw [Matrix.updateRow_self, at_slot]; simp [Disk.row, h]
    | some l =>
      rw [Matrix.updateRow_ne (by simp : A.slot (i,some l) ≠ A.slot (i,none))]
      by_cases hl : l = a
      · subst l
        rw [Matrix.updateRow_self, at_slot]
        simp [Disk.row]
      rw [Matrix.updateRow_ne (by simp [hl] : A.slot (i,some l) ≠ A.slot (i,some a)),
        at_slot, at_slot]
      simp [Disk.row, h, Ne.symm hl]
  rw [Matrix.updateRow_ne (not_exists.mp he none), Matrix.updateRow_ne (not_exists.mp he _),
    A.at_other j (not_exists.mp he)]

theorem adapt_one [IsDomain R] (hi : i ∉ S)
    (hs : Adapted L (A.mat ∅) (A.mat S)) (h : (A.disk i).pivot = some a) :
    Adapted L (A.mat ∅) (A.mat (insert i S)) := by
  let E := A.disk i
  let r := A.slot (i,some a)
  let v := A.slot (i,none)
  let idx := fun j => A.slot (i,some j)
  have hv : r ≠ v := by simp [r,v]
  have hr : A.mat S r = L.grad E.v := by
    unfold r
    rw [at_slot]
    simp [Disk.row, h, hi, E]
  have hu : A.mat S v = L.grad E.u := by
    unfold v
    rw [at_slot]
    simp [Disk.row, h, hi, E]
  have hx : ∀ l, l ≠ a → idx l ≠ r := by simp [idx,r]
  have hy : ∀ l, l ≠ a → L.grad (E.y l) = A.mat S (idx l) := by
    intro l hl
    unfold idx
    rw [at_slot]
    simp [Disk.row, h, hl.symm, E]
  have hd : (∑ l, (2*L.ι (E.y l)) • L.grad (E.y l)) +
      L.ι E.v • A.mat S v + L.ι E.u • A.mat S r = 0 := by
    rw [hu, hr]
    exact uv_relation L E.y E.u E.v E.equation A.add
  obtain ⟨b, hb⟩ := critical_relation (A.mat S) hv _ _ (fun l => L.ι (E.y l))
    (fun l => L.grad (E.y l)) a idx hx hy hd
  obtain ⟨c, hc⟩ := E.unit a h
  have he : L.ι c = 2 * L.ι (E.y a) := by rw [hc, map_mul, map_ofNat]
  rw [← he] at hb
  have hn := E.nonzero (by rw [show E.pivot = _ from h]; simp)
  have hm := Adapted.critical hs hv c _ hn _ b hb
  rw [hu] at hm
  rw [A.critical_mat h]
  exact hm

theorem adapt [IsDomain R] (S : Finset (Fin (t+1))) :
    Adapted L (A.mat ∅) (A.mat S) := by
  induction S using Finset.induction_on with
  | empty => exact .regular
  | @insert i S hi ih =>
    cases h : (A.disk i).pivot with
    | none => rw [A.regular_mat h]; exact ih
    | some a => exact A.adapt_one hi ih h

end LocalFrame.Rows

end BeyondBox.SphereBands
