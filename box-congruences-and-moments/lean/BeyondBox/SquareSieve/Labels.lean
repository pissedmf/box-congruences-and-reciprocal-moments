module

public import BeyondBox.SquareSieve.Absolute
public import BeyondBox.SquareSieve.Sieve
public import BeyondBox.Icosahedron.Sign
public import BeyondBox.Icosahedron.Critical
public import BeyondBox.SquareAlgebra.Residues
public import Mathlib.Tactic.Choose

/-!
# The even action on the roots and its open kernel
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Function Equiv Icosahedron SquareAlgebra

def axisU (K : Type*) [Field K] (x : Triple) := (x.2.1 : K) / x.1
def axisV (K : Type*) [Field K] (x : Triple) := (x.2.2 : K) / (x.1 : K) ^ 3
def poly (K : Type*) [Field K] (x : Triple) := fPoly (axisU K x) (axisV K x)

theorem poly_map {K L : Type*} [Field K] [Field L] (φ : K →+* L) (x : Triple) :
    (poly K x).map φ = poly L x := by
  rw [poly,poly,map_fPoly]
  simp [axisU,axisV]

/-- Labelling the five distinct roots, with their actual Galois action. -/
structure Labels (x : Triple) where
  root : Fin 5 → ClosureQ
  injective : Injective root
  roots : ∀ z, z ∈ (poly ClosureQ x).roots ↔ ∃ i, root i = z
  rep : GQ →* A5
  acts : ∀ (g : GQ) i, g (root i) = root ((rep g).val i)

variable {x : Triple}

theorem branch_ne (hd : 0 < x.1) (hR : 0 < -R x.1 x.2.1 x.2.2) :
    F (axisU ClosureQ x) (axisV ClosureQ x) ≠ 0 := by
  have h : ((R x.1 x.2.1 x.2.2 : ℤ) : ClosureQ) ≠ 0 := by
    exact_mod_cast (neg_pos.mp hR).ne
  have h₀ : (x.1 : ClosureQ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [cast_R, R_eq _ _ _ h₀] at h
  exact (mul_ne_zero_iff.mp h).2

private theorem roots_product (x : Triple) (h : F (axisU ClosureQ x) (axisV ClosureQ x) ≠ 0) :
    ∃ r : Fin 5 → ClosureQ, Injective r ∧
      (∀ z, z ∈ (poly ClosureQ x).roots ↔ ∃ i, r i = z) ∧
      poly ClosureQ x = ∏ i, (X - C (r i)) := by
  let f := poly ClosureQ x
  have hs : f.Splits := IsAlgClosed.splits _
  have hn : f.roots.Nodup := nodup_roots (separable_f _ _ h)
  let S := f.roots.toFinset
  have hc : Fintype.card S = 5 := by
    rw [Fintype.card_coe,show S = f.roots.toFinset from rfl,
      Multiset.toFinset_card_of_nodup hn,← hs.natDegree_eq_card_roots]
    exact fPoly_deg _ _
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := e.surjective (⟨z,Multiset.mem_toFinset.mpr hz⟩ : S)
      exact ⟨i,congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact Multiset.mem_toFinset.mp (e i).prop
  · calc
      _ = (f.roots.map (X - C ·)).prod := hs.eq_prod_roots_of_monic (fPoly_monic _ _)
      _ = ∏ z ∈ S, (X - C z) := by
        change _ = (S.val.map (X - C ·)).prod
        rw [show S.val = f.roots by simp [S,Multiset.dedup_eq_self.mpr hn]]
      _ = ∏ z : S, (X - C z.val) := (prod_finset_coe _ S).symm
      _ = _ := (Fintype.prod_equiv e _ _ fun _ => rfl).symm

theorem labels (hd : 0 < x.1) (hR : 0 < -R x.1 x.2.1 x.2.2) : Nonempty (Labels x) := by
  have h := branch_ne hd hR
  obtain ⟨r,hr,he,hprod⟩ := roots_product x h
  have root (g : GQ) (i : Fin 5) : ∃ j, r j = g (r i) := by
    apply (he _).mp
    have h₀ : (poly ClosureQ x).Splits := IsAlgClosed.splits _
    have h₁ := h₀.roots_map_of_injective (i := g.toRingEquiv.toRingHom) g.injective
    rw [poly_map] at h₁
    rw [h₁,Multiset.mem_map]
    exact ⟨r i,(he _).mpr ⟨i,rfl⟩,rfl⟩
  choose m hm using root
  have hmi (g : GQ) : Injective (m g) := by
    intro i j hij
    apply hr
    apply g.injective
    rw [← hm,← hm,hij]
  let π (g : GQ) : Perm (Fin 5) := Equiv.ofBijective (m g)
    ((Finite.injective_iff_bijective).mp (hmi g))
  have hπ (g : GQ) (i : Fin 5) : g (r i) = r (π g i) := (hm g i).symm
  have even (g : GQ) : π g ∈ A5 := by
    apply Equiv.Perm.mem_alternatingGroup.mpr
    have hf : g.toRingEquiv.toRingHom (F (axisU ClosureQ x) (axisV ClosureQ x)) =
        F (axisU ClosureQ x) (axisV ClosureQ x) := by
      rw [map_F]
      simp [axisU,axisV]
    have hs := root_sign (p := poly ClosureQ x) (fPoly_monic _ _) (fPoly_deg _ _)
      r hprod g.toRingEquiv.toRingHom (π g) (hπ g) (α := 1)
      (b := F (axisU ClosureQ x) (axisV ClosureQ x))
      (by rw [one_pow,one_mul]; exact discr_f _ _)
      h hf
    rw [map_one,mul_one] at hs
    simpa using hs.symm
  let ρ : GQ →* A5 := {
    toFun := fun g => ⟨π g,even g⟩
    map_one' := by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      exact hr (hπ 1 i).symm
    map_mul' := by
      intro g k
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply hr
      change r (π (g*k) i) = r (π g (π k i))
      rw [← hπ,← hπ,← hπ]
      rfl }
  exact ⟨⟨r,hr,he,ρ,hπ⟩⟩

theorem Labels.ker (L : Labels x) (g : GQ) :
    g ∈ L.rep.ker ↔ ∀ i, g (L.root i) = L.root i := by
  constructor
  · intro hg i
    rw [L.acts,MonoidHom.mem_ker.mp hg]
    rfl
  · intro hg
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact L.injective ((L.acts g i).symm.trans (hg i))

theorem Labels.opened (L : Labels x) : IsOpen (L.rep.ker : Set GQ) := by
  let E := IntermediateField.adjoin ℚ (Set.range L.root)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    fun z _ => IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic z)
  refine Subgroup.isOpen_mono (H₁ := E.fixingSubgroup) ?_
    (IntermediateField.fixingSubgroup_isOpen E)
  intro g hg
  apply (L.ker g).mpr
  intro i
  exact (E.mem_fixingSubgroup_iff g).mp hg _ (IntermediateField.subset_adjoin ℚ _
    (Set.mem_range_self i))

end BeyondBox.SquareSieve
