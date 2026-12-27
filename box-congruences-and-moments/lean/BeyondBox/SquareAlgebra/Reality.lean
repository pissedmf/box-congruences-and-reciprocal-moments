module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.FieldTheory.SplittingField.IsSplittingField

/-!
# Reality of a quintic splitting field from its five sign changes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open NumberField Polynomial

variable {p : ℚ[X]} (hd : p.natDegree = 5)
  (hr : ∃ S : Finset ℝ, S.card = 5 ∧ ∀ x ∈ S, (p.map (algebraMap ℚ ℝ)).eval x = 0)

private theorem compatible_eval {L : Type*} [Field L] [CharZero L] (p : ℚ[X])
    (φ : L →+* ℂ) (x : L) :
    (p.map (algebraMap ℚ ℂ)).eval (φ x) = φ ((p.map (algebraMap ℚ L)).eval x) := by
  rw [← eval_map_apply, Polynomial.map_map,
    show φ.comp (algebraMap ℚ L) = algebraMap ℚ ℂ from Subsingleton.elim _ _]

include hd hr in
theorem roots_totallyReal (L : Type*) [Field L] [CharZero L] :
    p.rootSet L ⊆ maximalRealSubfield L := by
  obtain ⟨S, hcard, hroot⟩ := hr
  let T := S.image Complex.ofReal
  have hc : T.card = 5 := (card_image_of_injective S Complex.ofReal_injective).trans hcard
  let q := p.map (algebraMap ℚ ℂ)
  have hq : q.natDegree = 5 :=
    (natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective p).trans hd
  have h₀ : q ≠ 0 := by intro h; rw [h, natDegree_zero] at hq; contradiction
  intro x hx φ
  have he : (p.map (algebraMap ℚ L)).eval x = 0 := by
    rw [eval_map]
    exact aeval_eq_zero_of_mem_rootSet hx
  by_cases hm : φ x ∈ T
  · obtain ⟨t, _, ht⟩ := mem_image.mp hm
    rw [← ht]
    exact Complex.conj_ofReal _
  have hs : (insert (φ x) T).val ⊆ q.roots := by
    intro w hw
    apply (mem_roots h₀).mpr
    change (p.map (algebraMap ℚ ℂ)).eval w = 0
    rcases mem_insert.mp hw with rfl | ht
    · rw [compatible_eval, he, map_zero]
    · obtain ⟨t, ht', rfl⟩ := mem_image.mp ht
      rw [← Complex.ofRealHom_eq_coe, compatible_eval, hroot t ht', map_zero]
  have h := card_le_degree_of_subset_roots hs
  rw [hq, card_insert_of_notMem hm, hc] at h
  omega

include hd hr in
theorem splitting_totallyReal (L : Type*) [Field L] [CharZero L] [p.IsSplittingField ℚ L] :
    IsTotallyReal L := by
  have : FiniteDimensional ℚ L := IsSplittingField.finiteDimensional L p
  rw [← maximalRealSubfield_eq_top_iff_isTotallyReal]
  let M : IntermediateField ℚ L := (maximalRealSubfield L).toIntermediateField
    (fun q φ => by
      change star (φ (q : L)) = φ (q : L)
      simp)
  have h : Algebra.adjoin ℚ (p.rootSet L) ≤ M.toSubalgebra :=
    Algebra.adjoin_le (roots_totallyReal hd hr L)
  rw [IsSplittingField.adjoin_rootSet] at h
  exact top_unique (fun x _ => h (show x ∈ (⊤ : Subalgebra ℚ L) from Set.mem_univ x))

end BeyondBox.SquareAlgebra
