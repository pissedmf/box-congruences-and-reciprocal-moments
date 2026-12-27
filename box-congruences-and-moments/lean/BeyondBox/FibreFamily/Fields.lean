module

public import BeyondBox.FibreFamily.Basis
public import BeyondBox.FibreFamily.Sections

/-!
# The projected field and the generic table field inside one completion
-/

@[expose] public section

noncomputable section

open Finset IntermediateField Module BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K ι J : Type} [Field K]

namespace Projection

def parameter (k : Type) [Field k] [Algebra k K] (r : K) : Subfield K :=
  (adjoin k {r}).toSubfield

def coordinate (k : Type) [Field k] [Algebra k K] (r : K)
    (D : Scale K) (x : ι → D.ring) : Subfield K :=
  (adjoin (adjoin k (Set.range (D.ring.subtype ∘ x))).toSubfield {r}).toSubfield

def table (k : Type) [Field k] [Algebra k K] (r : K)
    (D : Scale K) (x : ι → D.ring) : Subfield K :=
  (adjoin (parameter k r) (Set.range (D.ring.subtype ∘ x))).toSubfield

variable (k : Type) [Field k] [Algebra k K] (r : K) (D : Scale K)

theorem contain {B : Subfield K} (x : ι → D.ring)
    (hb : ∀ t, algebraMap k K t ∈ B) (hr : r ∈ B) (hx : ∀ i, (x i:K) ∈ B) :
    coordinate k r D x ≤ B := by
  apply adjoin_le_subfield
  · rintro a ⟨y,rfl⟩
    have h : (adjoin k (Set.range (D.ring.subtype ∘ x))).toSubfield ≤ B :=
      adjoin_le_subfield k _ (by rintro _ ⟨t,rfl⟩; exact hb t)
        (by rintro _ ⟨i,rfl⟩; exact hx i)
    exact h y.property
  exact Set.singleton_subset_iff.mpr hr

theorem parameter_le (x : ι → D.ring) : parameter k r ≤ coordinate k r D x := by
  apply adjoin_le_subfield
  · rintro a ⟨y,rfl⟩
    let B := adjoin k (Set.range (D.ring.subtype ∘ x))
    exact (adjoin B.toSubfield {r}).algebraMap_mem
      (⟨_,B.algebraMap_mem y⟩ : B.toSubfield)
  exact Set.singleton_subset_iff.mpr (subset_adjoin _ _ (Set.mem_singleton _))

theorem coordinate_mem (x : ι → D.ring) (i : ι) : (x i:K) ∈ coordinate k r D x := by
  let B := adjoin k (Set.range (D.ring.subtype ∘ x))
  exact (adjoin B.toSubfield {r}).algebraMap_mem
    (⟨_,subset_adjoin k _ (Set.mem_range_self i)⟩ : B.toSubfield)

def chosen (x : ι → D.ring) : ι → coordinate k r D x :=
  fun i => ⟨_,coordinate_mem k r D x i⟩

@[instance_reducible] def coeff (x : ι → D.ring) : Algebra (parameter k r) (coordinate k r D x) :=
  (Subfield.inclusion (parameter_le k r D x)).toAlgebra

theorem tower (x : ι → D.ring) :
    letI := coeff k r D x
    IsScalarTower (parameter k r) (coordinate k r D x) K := by
  let := coeff k r D x
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem subset (x : ι → D.ring) (f : J → ι) :
    coordinate k r D (x ∘ f) ≤ table k r D x := by
  let E := adjoin (parameter k r) (Set.range (D.ring.subtype ∘ x))
  apply contain
  · exact fun a => E.algebraMap_mem (⟨_,(adjoin k {r}).algebraMap_mem a⟩ : parameter k r)
  · exact E.algebraMap_mem
      (⟨_,subset_adjoin k _ (Set.mem_singleton r)⟩ : parameter k r)
  exact fun j => subset_adjoin _ (Set.range (D.ring.subtype ∘ x))
    (Set.mem_range_self (f j))

def fieldSpace (x : ι → D.ring) (f : J → ι) :
    Submodule (coordinate k r D (x ∘ f)) K where
  carrier := table k r D x
  zero_mem' := (table k r D x).zero_mem
  add_mem' := (table k r D x).add_mem
  smul_mem' a _ h := (table k r D x).mul_mem (subset k r D x f a.property) h

def growth (x : ι → D.ring) (f : J → ι) (d : ℕ) :=
  letI := coeff k r D (x ∘ f)
  Profile (fun t => finrank (parameter k r) (piece (parameter k r) (chosen k r D (x ∘ f)) t))
    (fun t => finrank (parameter k r) (piece (parameter k r) (D.ring.subtype ∘ x) t)) d

def bound [Finite ι] [Finite J] (x : ι → D.ring) (f : J → ι) {d : ℕ}
    (h : growth k r D x f d) : Hilbert (fieldSpace k r D x f) d := by
  letI := coeff k r D (x ∘ f)
  letI := tower k r D (x ∘ f)
  exact hilbert (F := parameter k r) (D.ring.subtype ∘ x) (chosen k r D (x ∘ f)) f
    (fun _ => rfl) (fun _ ha => ha) h

end Projection

end BeyondBox.FibreFamily
