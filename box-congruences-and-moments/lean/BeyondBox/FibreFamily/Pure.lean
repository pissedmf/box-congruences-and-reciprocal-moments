module

public import BeyondBox.FibreFamily.Rational

/-!
# An explicit bound for lost derivations in finite extensions
-/

@[expose] public section

noncomputable section

open Finset Polynomial IntermediateField Module
open scoped Classical

namespace BeyondBox.FibreFamily

variable {ι F L : Type} [Field F] [Field L] [Algebra F L]

theorem Active.surjective {z : ι → F} {I : Finset ι} (h : Active z I)
    (hf : Function.Surjective (algebraMap F L)) :
    Active (fun i => algebraMap F L (z i)) I := by
  intro i hi
  obtain ⟨D,hD⟩ := h i hi
  let f := (algebraMap F L).toIntAlgHom
  have hs : Function.Surjective f := hf
  have hd (a : F) (ha : f a = 0) : f (D a) = 0 := by
    have he : a = 0 := f.injective (ha.trans (map_zero f).symm)
    rw [he,map_zero,map_zero]
  refine ⟨Derivation.liftOfSurjective hs hd,fun j hj => ?_⟩
  change Derivation.liftOfSurjective hs hd (f (z j)) = _
  refine (Derivation.liftOfSurjective_apply (f := f) hs hd (z j)).trans ?_
  rw [hD _ hj]
  split <;> simp

/-- At each purely inseparable step an entire family of derivations can
be retained after discarding at most one coordinate. -/
theorem Active.pure {F : Type} [Field F] (L : Type) [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsPurelyInseparable F L]
    {p : ℕ} [ExpChar L p] (hp : p.Prime) {z : ι → F} {I : Finset ι}
    (h : Active z I) :
    ∃ J ⊆ I, p ^ (I.card - J.card) ≤ finrank F L ∧
      Active (fun i => algebraMap F L (z i)) J := by
  let : ExpChar F p := (algebraMap F L).expChar (algebraMap F L).injective p
  by_cases hs : Function.Surjective (algebraMap F L)
  · exact ⟨I,Subset.rfl,by rw [Nat.sub_self,pow_zero]; exact finrank_pos,h.surjective hs⟩
  unfold Function.Surjective at hs
  push Not at hs
  obtain ⟨x,hx⟩ := hs
  have hn : finrank F F⟮x⟯ ≠ 1 := by
    intro he
    obtain ⟨a,ha⟩ := finrank_adjoin_simple_eq_one_iff.mp he
    exact hx a ha
  have hi : IsIntegral F x := (IsAlgebraic.of_finite F x).isIntegral
  obtain ⟨n,c,hm⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C F p x
  have he : finrank F F⟮x⟯ = p^n := by
    rw [adjoin.finrank hi,hm,natDegree_X_pow_sub_C]
  have hm' : p ≤ finrank F F⟮x⟯ := by
    rw [he]
    exact Nat.le_self_pow (by rintro rfl; exact hn (he.trans (pow_zero p))) _
  have ht := finrank_mul_finrank F F⟮x⟯ L
  have hlt : finrank F⟮x⟯ L < finrank F L := by
    rw [← ht]
    exact lt_mul_of_one_lt_left finrank_pos (hp.one_lt.trans_le hm')
  obtain ⟨J,hJ,hIJ,hD⟩ := h.adjoin x hi hm
  obtain ⟨K,hK,hpK,hA⟩ := Active.pure (F := ↥F⟮x⟯) L hp hD
  refine ⟨K,hK.trans hJ,?_,?_⟩
  · calc
      _ ≤ p ^ (1 + (J.card - K.card)) := Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ finrank F L := by
        rw [pow_add,pow_one,← ht]
        exact Nat.mul_le_mul hm' hpK
  · simp_rw [IsScalarTower.algebraMap_apply F F⟮x⟯ L]
    exact hA
termination_by finrank F L

theorem Active.extension (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L]
    {p : ℕ} [ExpChar L p] (hp : p.Prime) {z : ι → F} {I : Finset ι}
    (h : Active z I) :
    ∃ J ⊆ I, p ^ (I.card - J.card) ≤ finrank F L ∧
      Active (fun i => algebraMap F L (z i)) J := by
  let E := separableClosure F L
  have : Algebra.FormallyEtale F E := Algebra.FormallyEtale.of_isSeparable _ _
  have he : Active (fun i => algebraMap F E (z i)) I := h.smooth E
  obtain ⟨J,hJ,hd,hA⟩ := he.pure L hp
  refine ⟨J,hJ,hd.trans ?_,?_⟩
  · rw [← finrank_mul_finrank F E L]
    exact Nat.le_mul_of_pos_left _ finrank_pos
  · simp_rw [IsScalarTower.algebraMap_apply F E L]
    exact hA

/-- Exact finite form of the differential-rank estimate for an embedded
rational subfield of the normalization residue field. -/
theorem many_partials (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L]
    {k : Type} [Field k] [Algebra k F]
    {p : ℕ} [ExpChar L p] (hp : p.Prime) {z : ι → F} (I : Finset ι)
    (hz : AlgebraicIndependent k z) (hg : IntermediateField.adjoin k (Set.range z) = ⊤) :
    ∃ J ⊆ I, p ^ (I.card - J.card) ≤ finrank F L ∧
      Active (fun i => algebraMap F L (z i)) J :=
  (rational_active hz hg I).extension L hp

end BeyondBox.FibreFamily
