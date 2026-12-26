module

public import BeyondBox.Cone.Weighted

/-!
# Weighted specialization

Adapted from BoxMoments.Witness.Descent and Closed.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset BoxMoments
open scoped Classical

namespace BeyondBox.Cone

variable {R ι : Type} [CommRing R] [Fintype ι] {K : ℕ}

variable {E : Equations R ι K} {L M : Type*} [Field L] [Field M]

theorem descend (k : Type*) [Field k] [Algebra k L] [Algebra k M] [IsAlgClosed M]
    (φ : R →+* k) (h : Normal E ((algebraMap k L).comp φ)) :
    Admits E ((algebraMap k M).comp φ) := by
  obtain ⟨a,ha,j,hj⟩ := h
  let A := Algebra.adjoin k (Set.range a)
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range a)
  let b := fun s => (⟨a s,Algebra.subset_adjoin (Set.mem_range_self s)⟩ : A)
  have hb : Root E ((algebraMap k A).comp φ) b := by
    apply Root.reflect A.val.toRingHom Subtype.val_injective
    exact ha
  obtain ⟨f⟩ := BoxMoments.Curves.point (K := k) M A
  have he : f.toRingHom.comp ((algebraMap k A).comp φ) = (algebraMap k M).comp φ :=
    RingHom.ext fun x => f.commutes (φ x)
  refine ⟨f.toRingHom ∘ b,he ▸ hb.map f.toRingHom,j,?_⟩
  have ht : b j = 1 := Subtype.ext hj
  simp [ht]

theorem normal_admits [IsAlgClosed M] {φ : R →+* L} {ψ : R →+* M}
    (he : RingHom.ker φ = RingHom.ker ψ) (h : Normal E φ) : Admits E ψ := by
  have := RingHom.ker_isPrime ψ
  let P := RingHom.ker ψ
  let k := FractionRing (R ⧸ P)
  let g := (algebraMap (R ⧸ P) k).comp (Ideal.Quotient.mk P)
  obtain ⟨f,hf⟩ := Witness.to_field he
  obtain ⟨f',hf'⟩ := Witness.to_field (φ := ψ) rfl
  let := f.toAlgebra
  let := f'.toAlgebra
  change (algebraMap k L).comp g = φ at hf
  change (algebraMap k M).comp g = ψ at hf'
  rw [← hf] at h
  rw [← hf']
  exact descend k g h

theorem closed {L : Type} [Field L] [IsAlgClosed L] [IsAlgClosed M] (hs : Stable E)
    {f : R →+* L} {g : R →+* M}
    (hle : RingHom.ker f ≤ RingHom.ker g) (h : Admits E f) : Admits E g := by
  have := RingHom.ker_isPrime g
  obtain ⟨V,ψ,hψ,he⟩ := Witness.specialize_at f (RingHom.ker g) hle
  rw [← hψ] at h
  obtain ⟨b,hb,j,hj⟩ := integral hs V ψ h
  apply normal_admits he
  exact ⟨_,hb.map (IsLocalRing.residue V),j,
    (congrArg (IsLocalRing.residue V) hj).trans (map_one _)⟩

end BeyondBox.Cone
