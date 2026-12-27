module

public import BeyondBox.SphereBands.Critical

/-!
# Differentials in the original spherical charts
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.SphereBands


namespace LocalFrame

variable {R K : Type*} [CommRing R] [Field K] {n k t : ℕ}

def grad (L : LocalFrame R K n) (u : R) := fun j => L.ι (L.D j u)

/-- Coordinates on one unit quadric. When a projected coordinate is
omitted, the two free coordinates are u and v. The ordinary case uses
one additional free coordinate w. -/
structure Disk (L : LocalFrame R K n) (k : ℕ) where
  y : Fin k → R
  u : R
  v : R
  w : R
  pivot : Option (Fin k)
  equation : (∑ j, y j ^ 2) + u*v = 1
  unit : ∀ a, pivot = some a → IsUnit (2*y a)
  monomial : pivot ≠ none → ∃ (h : ℕ) (b : Rˣ), u = L.s^h * b

namespace Disk

variable {L : LocalFrame R K n} (E : Disk L k)

def row (processed : Prop) [Decidable processed] (j : Option (Fin k)) : Fin n → K :=
  match j with
  | some a => if E.pivot = some a ∧ ¬processed then L.grad E.v else L.grad (E.y a)
  | none => if E.pivot = none then L.grad E.w else
    if processed then (L.ι E.u)⁻¹ • L.grad E.u else L.grad E.u

theorem row_y (a : Fin k) : E.row True (some a) = L.grad (E.y a) := by simp [row]

theorem row_free : L.Auxiliary (E.row True none) := by
  by_cases h : E.pivot = none
  · exact .inl ⟨E.w, by simp [row, h, grad]⟩
  obtain ⟨a, b, hb⟩ := E.monomial h
  exact .inr ⟨a, b, by simp [row, h, grad, hb, div_eq_inv_mul]⟩

theorem nonzero [IsDomain R] (h : E.pivot ≠ none) : L.ι E.u ≠ 0 := by
  obtain ⟨a, b, hb⟩ := E.monomial h
  intro h'
  have hz := L.inj (h'.trans (map_zero L.ι).symm)
  exact (mul_ne_zero (pow_ne_zero a L.nonzero) b.ne_zero) (hb.symm.trans hz)

end Disk

/-- An injection labels the rows corresponding to sites. Unlabelled rows
come from the local normal parameters. -/
structure Rows (L : LocalFrame R K n) (k t : ℕ) where
  add : ∀ i x z, L.D i (x+z) = L.D i x + L.D i z
  disk : Fin (t+1) → Disk L k
  slot : Fin (t+1) × Option (Fin k) ↪ Fin n
  param : Fin n → R

namespace Rows

variable {L : LocalFrame R K n} (A : Rows L k t)

def tag (j : Fin n) : Option (Fin (t+1) × Option (Fin k)) :=
  if h : ∃ p, A.slot p = j then some h.choose else none

@[simp] theorem tag_slot (p : Fin (t+1) × Option (Fin k)) :
    A.tag (A.slot p) = some p := by
  have h : ∃ q, A.slot q = A.slot p := ⟨p, rfl⟩
  rw [tag, dite_eq_left h, A.slot.injective h.choose_spec]

theorem slot_tag {j : Fin n} {p : Fin (t+1) × Option (Fin k)}
    (h : A.tag j = some p) : A.slot p = j := by
  unfold tag at h
  split at h
  · rename_i he
    have hp := Option.some.inj h
    exact hp ▸ he.choose_spec
  contradiction

/-- The sites in S have had their volume rows replaced by their
logarithmic forms. -/
def mat (S : Finset (Fin (t+1))) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun j => match A.tag j with
    | some (i, b) => (A.disk i).row (i ∈ S) b
    | none => L.grad (A.param j)

theorem at_slot (S : Finset (Fin (t+1))) (i : Fin (t+1)) (b : Option (Fin k)) :
    A.mat S (A.slot (i,b)) = (A.disk i).row (i ∈ S) b := by
  funext v
  simp [mat]

theorem at_param (S : Finset (Fin (t+1))) {j : Fin n} (h : A.tag j = none) :
    A.mat S j = L.grad (A.param j) := by
  funext v
  simp [mat, h]

theorem at_other {S : Finset (Fin (t+1))} {i : Fin (t+1)} (j : Fin n)
    (h : ∀ b, j ≠ A.slot (i,b)) :
    A.mat (insert i S) j = A.mat S j := by
  cases ht : A.tag j with
  | none => rw [A.at_param _ ht, A.at_param _ ht]
  | some p =>
    obtain ⟨l,b⟩ := p
    have he := A.slot_tag ht
    have hl : l ≠ i := by rintro rfl; exact h b he.symm
    rw [← he, at_slot, at_slot]
    cases b <;> simp [Disk.row, hl]

end Rows

end LocalFrame

end BeyondBox.SphereBands
