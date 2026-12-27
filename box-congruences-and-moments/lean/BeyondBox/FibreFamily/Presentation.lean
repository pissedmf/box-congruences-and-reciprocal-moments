module

public import BeyondBox.FibreFamily.Fields

/-!
# Recovering the residue presentation from the chosen coordinates and density
-/

@[expose] public section

noncomputable section

open Finset IntermediateField Module BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K k ι J : Type} [Field K] [Field k] {D : Scale K} {A P : Subfield K}

theorem on_ground [Algebra k D.Res] {u : ι → D.Res}
    (h : AlgebraicIndependent k u) (he : ground D P = (adjoin k (Set.range u)).toSubfield) :
    ∃ φ : k →+* ground D P, ∃ z : ι → ground D P,
      letI := φ.toAlgebra
      AlgebraicIndependent k z ∧ adjoin k (Set.range z) = ⊤ ∧
        ∀ i, (z i : D.Res) = u i := by
  let φ := (algebraMap k D.Res).codRestrict (ground D P)
    (fun a => by rw [he]; exact (adjoin k _).algebraMap_mem a)
  let := φ.toAlgebra
  let g : ground D P →ₐ[k] D.Res := {
    (ground D P).subtype with
    commutes' := fun _ => rfl }
  let z (i) : ground D P := ⟨u i,by rw [he]; exact subset_adjoin k _ (Set.mem_range_self i)⟩
  refine ⟨φ,z,AlgebraicIndependent.of_comp g h,?_,fun _ => rfl⟩
  apply top_unique
  intro a _
  have ha : g a ∈ adjoin k (Set.range u) := by
    change g a ∈ (adjoin k (Set.range u)).toSubfield
    rw [← he]
    exact a.property
  obtain ⟨p,q,hq⟩ := (mem_adjoin_range_iff k _ _).mp ha
  apply (mem_adjoin_range_iff _ _ _).mpr
  refine ⟨p,q,g.injective ?_⟩
  rw [map_div₀]
  change g a = g (MvPolynomial.aeval z p) / g (MvPolynomial.aeval z q)
  rw [MvPolynomial.comp_aeval_apply,MvPolynomial.comp_aeval_apply]
  exact hq

theorem residue_tower (h : P ≤ A) :
    letI := (Subfield.inclusion (ground_mono D h)).toAlgebra
    IsScalarTower (ground D P) (ground D A) D.Res := by
  let := (Subfield.inclusion (ground_mono D h)).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Density of the generic function field in the chosen completed branch. -/
def DenseAt (D : Scale K) (A P : Subfield K) : Prop :=
  ∀ x ∈ A, ∀ t : ℝ, ∃ y ∈ P, D.high (y-x) t

theorem DenseAt.residues [Algebra k K] {r : K} (x : ι → D.ring) (f : J → ι)
    (h : DenseAt D A (Projection.table k r D x)) (a : ground D A) :
    (a : D.Res) ∈ reduction D (Projection.coordinate k r D (x ∘ f))
      (Projection.fieldSpace k r D x f) := by
  obtain ⟨u,hu,he⟩ := a.property
  obtain ⟨y,hy,hv⟩ := h _ hu 1
  have hi : D.high y 0 := by
    simpa only [sub_add_cancel] using D.add (D.lower hv zero_le_one) (D.nonnegative u)
  refine ⟨D.inside hi,hy,?_⟩
  rw [← he,← sub_eq_zero,← map_sub]
  exact D.vanishes _ 1 one_pos hv

end BeyondBox.FibreFamily
