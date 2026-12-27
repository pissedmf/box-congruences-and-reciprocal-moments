module

public import BeyondBox.FibreFamily.RootField
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Lifting an arbitrary reduced coordinate transcendence basis
-/

@[expose] public section

noncomputable section

open Finset IntermediateField BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K k ι : Type} [Field K] [Field k] {D : Scale K}
  [Algebra k K] [Algebra k D.Res] {x : ι → D.ring}

structure IndependentLifts (k : Type) [Field k] (D : Scale K)
    [Algebra k K] [Algebra k D.Res] (x : ι → D.ring) : Prop where
  constant : D.Constants (algebraMap k K)
  compatible : constant.reduce = algebraMap k D.Res
  free : AlgebraicIndependent k (D.red ∘ x)

namespace IndependentLifts

variable (H : IndependentLifts k D x)

include H in
theorem polynomial {p : MvPolynomial ι k} (hp : p ≠ 0) :
    ∃ a : D.ring, (a : K) = MvPolynomial.aeval (D.ring.subtype ∘ x) p ∧
      D.red a = MvPolynomial.aeval (D.red ∘ x) p ∧ D.red a ≠ 0 := by
  let a := MvPolynomial.eval₂Hom H.constant.lift x p
  have hr : D.red a = MvPolynomial.aeval (D.red ∘ x) p := by
    dsimp only [a]
    rw [MvPolynomial.map_eval₂Hom,MvPolynomial.aeval_eq_eval₂Hom]
    exact MvPolynomial.eval₂Hom_congr H.compatible rfl rfl
  refine ⟨a,?_,hr,fun hn => hp (H.free.eq_zero_of_aeval_eq_zero p (hr.symm.trans hn))⟩
  change D.ring.subtype (MvPolynomial.eval₂Hom H.constant.lift x p) = _
  rw [MvPolynomial.map_eval₂Hom,MvPolynomial.aeval_eq_eval₂Hom]
  rfl

include H in
theorem independent : AlgebraicIndependent k (D.ring.subtype ∘ x) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hn
  obtain ⟨a,ha,_,he⟩ := H.polynomial hn
  exact ((D.unit_iff a).mp he).nz (ha.trans hp)

include H in
theorem fraction {y : K}
    (hy : y ∈ adjoin k (Set.range (D.ring.subtype ∘ x))) (hn : y ≠ 0) :
    ∃ a : D.ring, (a:K) = y ∧ D.Exact y 0 ∧
      D.red a ∈ adjoin k (Set.range (D.red ∘ x)) := by
  obtain ⟨p,q,he⟩ := (mem_adjoin_range_iff k _ _).mp hy
  have hp : p ≠ 0 := by
    intro h
    rw [h,map_zero,zero_div] at he
    exact hn he
  have hq : q ≠ 0 := by
    intro h
    rw [h,map_zero,div_zero] at he
    exact hn he
  obtain ⟨a,ha,ra,na⟩ := H.polynomial hp
  obtain ⟨b,hb,rb,nb⟩ := H.polynomial hq
  rw [← ha,← hb] at he
  have hy' : D.Exact y 0 := by
    rw [he,div_eq_mul_inv]
    simpa only [neg_zero,zero_add] using ((D.unit_iff a).mp na).mul ((D.unit_iff b).mp nb).inv
  let c := D.inside hy'.high
  have hc : c*b = a := Subtype.ext ((eq_div_iff ((D.unit_iff b).mp nb).nz).mp he)
  have hr : D.red c = D.red a / D.red b := by rw [eq_div_iff nb,← map_mul,hc]
  refine ⟨c,rfl,hy',?_⟩
  rw [hr,ra,rb]
  exact (mem_adjoin_range_iff k _ _).mpr ⟨p,q,rfl⟩

include H in
theorem trivial :
    D.Constants (adjoin k (Set.range (D.ring.subtype ∘ x))).toSubfield.subtype := by
  constructor
  intro y
  change D.high (y:K) 0
  by_cases h : (y:K) = 0
  · rw [h]
    exact D.zero _
  obtain ⟨_,_,hy,_⟩ := H.fraction y.property h
  exact hy.high

include H in
theorem reduction :
    ground D (adjoin k (Set.range (D.ring.subtype ∘ x))).toSubfield =
      (adjoin k (Set.range (D.red ∘ x))).toSubfield := by
  apply le_antisymm
  · rintro y ⟨a,ha,rfl⟩
    by_cases hn : (a:K) = 0
    · rw [show a = 0 from Subtype.ext hn,map_zero]
      exact Subfield.zero_mem _
    obtain ⟨b,hb,_,hr⟩ := H.fraction ha hn
    rwa [show a = b from Subtype.ext hb.symm]
  apply adjoin_le_subfield
  · rintro y ⟨a,rfl⟩
    exact ⟨H.constant.lift a,(adjoin k _).algebraMap_mem a,
      DFunLike.congr_fun H.compatible a⟩
  rintro y ⟨i,rfl⟩
  exact ⟨x i,subset_adjoin k _ (Set.mem_range_self i),rfl⟩

include H in
theorem with_root {r : K} {t : ℝ} (hr : D.Exact r t) (ht : 0 < t) :
    ground D (adjoin (adjoin k (Set.range (D.ring.subtype ∘ x))).toSubfield
      {r}).toSubfield = (adjoin k (Set.range (D.red ∘ x))).toSubfield :=
  (root_reduction H.trivial hr ht).trans H.reduction

end IndependentLifts

end BeyondBox.FibreFamily
