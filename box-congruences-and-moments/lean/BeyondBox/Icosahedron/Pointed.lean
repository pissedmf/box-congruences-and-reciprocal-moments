module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# A lower bound from an irreducible factor after marking a root
-/

@[expose] public section

noncomputable section

open Polynomial MulAction
open scoped Classical

namespace BeyondBox.Icosahedron


variable {E M : Type*} [Field E] [Field M]

theorem factor_degree_le_gal_card {p q : M[X]} (hs : p.Separable)
    (hq : q ∣ p) (hi : Irreducible q) (hd : 0 < q.natDegree) :
    q.natDegree ≤ Nat.card p.Gal := by
  let j := algebraMap M p.SplittingField
  have e : (q.map j).degree ≠ 0 := by
    rw [degree_map]
    exact (natDegree_pos_iff_degree_pos.mp hd).ne'
  have ht := (SplittingField.splits p).of_dvd
    ((Polynomial.map_ne_zero_iff j.injective).mpr hs.ne_zero) (Polynomial.map_dvd j hq)
  let y := rootOfSplits ht e
  have hy : aeval y q = 0 := by
    rw [← eval_map_algebraMap]
    exact eval_rootOfSplits ht e
  rw [Gal.card_of_separable hs]
  calc
    _ = (minpoly M y).natDegree := by
      rw [← minpoly.eq_of_irreducible hi hy, natDegree_mul_C
        (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero))]
    _ ≤ _ := minpoly.natDegree_le y

set_option backward.isDefEq.respectTransparency.types false in
/-- An extension in which one root is rational gives a lower bound on the
order of the stabilizer of that root. -/
theorem gal_card_of_point [Algebra E M] {p : E[X]} (hi : Irreducible p)
    (hs : p.Separable) (x : M) (hx : (p.map (algebraMap E M)).eval x = 0) :
    p.natDegree * Nat.card (p.map (algebraMap E M)).Gal ≤ Nat.card p.Gal := by
  let q := p.map (algebraMap E M)
  let L := q.SplittingField
  have ht : (p.map (algebraMap E L)).Splits := by
    rw [IsScalarTower.algebraMap_eq E M L, ← Polynomial.map_map]
    exact SplittingField.splits q
  let : Fact ((p.map (algebraMap E L)).Splits) := ⟨ht⟩
  let : IsPretransitive p.Gal (p.rootSet L) := Gal.galAction_isPretransitive p L hi
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap E M).injective).mpr hi.ne_zero
  have hroots : q.rootSet L = p.rootSet L := rootSet_map (R := L) (T := M) p
  let a : p.rootSet L := ⟨algebraMap M L x, by
    rw [← hroots, mem_rootSet, aeval_algebraMap_apply_eq_algebraMap_eval]
    exact ⟨hq, by rw [show q.eval x = 0 from hx, map_zero]⟩⟩
  let g : q.Gal → stabilizer p.Gal a := fun σ =>
    ⟨Gal.restrict p L (AlgEquiv.restrictScalars E σ), by
      rw [mem_stabilizer_iff]
      apply Subtype.ext
      rw [Gal.restrict_smul, AlgEquiv.restrictScalars_apply]
      exact σ.commutes x⟩
  have hg : Function.Injective g := by
    intro σ τ h
    apply Gal.ext
    intro z hz
    let b : p.rootSet L := ⟨z, hroots ▸ hz⟩
    have he := congrArg (fun t : stabilizer p.Gal a => ((t.val • b : p.rootSet L) : L)) h
    change ((Gal.restrict p L (AlgEquiv.restrictScalars E σ) • b : p.rootSet L) : L) =
      ((Gal.restrict p L (AlgEquiv.restrictScalars E τ) • b : p.rootSet L) : L) at he
    rw [Gal.restrict_smul, Gal.restrict_smul] at he
    exact he
  have hc := Nat.card_congr (orbitProdStabilizerEquivGroup p.Gal a)
  rw [Nat.card_prod, orbit_eq_univ, Nat.card_univ,
    Nat.card_eq_fintype_card (α := p.rootSet L), card_rootSet_eq_natDegree hs ht] at hc
  rw [← hc]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective g hg)

theorem gal_card_of_point_factor [Algebra E M] {p : E[X]} (hi : Irreducible p)
    (hs : p.Separable) (x : M) (hx : (p.map (algebraMap E M)).eval x = 0)
    {q : M[X]} (hq : q ∣ p.map (algebraMap E M)) (hqi : Irreducible q)
    (hd : 0 < q.natDegree) : p.natDegree * q.natDegree ≤ Nat.card p.Gal :=
  (Nat.mul_le_mul_left _ (factor_degree_le_gal_card hs.map hq hqi hd)).trans
    (gal_card_of_point hi hs x hx)

end BeyondBox.Icosahedron
