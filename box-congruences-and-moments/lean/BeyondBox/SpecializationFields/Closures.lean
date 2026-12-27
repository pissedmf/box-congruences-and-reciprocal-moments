module

public import BeyondBox.SpecializationFields.Arithmetic
public import BeyondBox.SpecializationFields.Density
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Squarefree.Basic

/-!
# Counting symmetric closures via the Galois correspondence
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.SpecializationFields

namespace EmbeddedField

/-- Every member of a fibre is recovered from a subgroup of the same Galois
group. This bound is uniform in the closure and its discriminant. -/
theorem closure_fibres {α G : Type*} [Group G] [Fintype G]
    (base : α → EmbeddedField) (hinj : Function.Injective base)
    (hgroup : ∀ x, HasGroup G (base x).galoisClosure) :
    BoundedFibres (fun x => (base x).galoisClosure) (2 ^ Fintype.card G) := by
  intro E S h
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  have hg : HasGroup G E := by rw [← h x hx]; exact hgroup x
  let : IsGalois ℚ E.1 := hg.1
  let : FiniteDimensional ℚ E.1 := E.2
  let e : (E.1 ≃ₐ[ℚ] E.1) ≃ G := hg.2.some.toEquiv
  let : Fintype (E.1 ≃ₐ[ℚ] E.1) := Fintype.ofEquiv G e.symm
  have hsub (z : ↥S) : (base z.1).1 ≤ E.1 := by
    rw [← h z.1 z.2]
    exact (base z.1).le_galoisClosure
  let k (z : ↥S) : IntermediateField ℚ E.1 := IntermediateField.restrict (hsub z)
  let j (z : ↥S) : Set (E.1 ≃ₐ[ℚ] E.1) := (k z).fixingSubgroup
  have hJ : Function.Injective j := by
    intro u v huv
    have he : (k u).fixingSubgroup = (k v).fixingSubgroup := SetLike.coe_injective huv
    have hk : k u = k v := by
      rw [← IsGalois.fixedField_fixingSubgroup (k u), he,
        IsGalois.fixedField_fixingSubgroup]
    apply Subtype.ext
    apply hinj
    apply Subtype.ext
    calc
      (base u.1).1 = IntermediateField.lift (k u) := (IntermediateField.lift_restrict _).symm
      _ = IntermediateField.lift (k v) := by rw [hk]
      _ = (base v.1).1 := IntermediateField.lift_restrict _
  have hc := Fintype.card_le_of_injective j hJ
  rwa [Fintype.card_coe,Fintype.card_set,Fintype.card_congr e] at hc

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)

/-- A degree n subfield with squarefree discriminant and full symmetric closure. -/
abbrev SymmetricSubfield (n : ℕ) :=
  {E : EmbeddedField // Module.finrank ℚ E.1 = n ∧ Squarefree E.absDisc ∧
    HasGroup (Sym n) E.galoisClosure}

def squarefreeFields (n : ℕ) (Y : ℝ) : Finset (SymmetricSubfield n) :=
  (finite_at Y).toFinset.subtype _

@[simp] theorem mem_squarefreeFields {n : ℕ} {Y : ℝ} {E : SymmetricSubfield n} :
    E ∈ squarefreeFields n Y ↔ (E.1.absDisc : ℝ) ≤ Y := by
  simp [squarefreeFields]

/-- The tame discriminant formula for transpositions and a bound at the
finitely many wild primes. Z carries enough powers to absorb the latter. -/
structure RegularIndices (n Z : ℕ) : Prop where
  positive : 0 < Z
  tame : ∀ (E : SymmetricSubfield n) (p : ℕ), p.Prime → ¬ p ∣ Z →
    2 * E.1.galoisClosure.absDisc.factorization p =
      if p ∣ E.1.absDisc then n.factorial else 0
  wild : ∀ (E : SymmetricSubfield n) (p : ℕ), p.Prime → p ∣ Z →
    2 * E.1.galoisClosure.absDisc.factorization p ≤ Z.factorization p

theorem symmetric_total {n Z : ℕ} (localData : RegularIndices n Z)
    (bsw : Lower (fun Y => (squarefreeFields n Y).card) (1/2 + 1/((n : ℝ)-1))) :
    Lower (total (Sym n)) ((1 + 2/((n : ℝ)-1)) / (n.factorial : ℝ)) := by
  have hb := closure_fibres (G := Sym n) (fun E : SymmetricSubfield n => E.1)
    Subtype.val_injective (fun E => E.2.2.2)
  apply symmetric_denominator (squarefreeFields n) (gFields (Sym n))
    (fun E => E.1.galoisClosure) (by positivity) hb (Nat.factorial_pos n)
      localData.positive bsw
  apply Eventually.of_forall
  intro Y E hE
  apply mem_gFields.mpr
  refine ⟨?_,E.2.2.2⟩
  apply closure_discriminant E.1.absDisc_pos E.1.galoisClosure.absDisc_pos
    localData.positive _ (localData.wild E) (mem_squarefreeFields.mp hE)
  intro p hp hbad
  rw [localData.tame E p hp hbad]
  split_ifs with hd
  · exact Nat.le_mul_of_pos_right _ (hp.factorization_pos_of_dvd E.1.absDisc_pos.ne' hd)
  exact Nat.zero_le _

end EmbeddedField

end BeyondBox.SpecializationFields
