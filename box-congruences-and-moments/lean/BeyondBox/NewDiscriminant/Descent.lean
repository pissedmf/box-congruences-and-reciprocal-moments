module

public import BeyondBox.NewDiscriminant.Orbits
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Rational descent of a stable ordering orbit on the quotient
-/

@[expose] public section

noncomputable section

open Equiv AlgebraicGeometry CategoryTheory BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.NewDiscriminant

namespace Descent

variable {W : Scheme.{0}} {L : Type} [Field L] [Algebra ℚ L] [IsGalois ℚ L]

abbrev Geometric (L : Type) [Field L] (W : Scheme.{0}) :=
  Spec (CommRingCat.of L) ⟶ W

def changeField (L : Type) [Field L] [Algebra ℚ L] (q : rationalBase ⟶ W) : Geometric L W :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ L)) ≫ q

def conjugate (σ : L ≃ₐ[ℚ] L) (q : Geometric L W) : Geometric L W :=
  Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ q

/-- The residue embedding of a fixed point takes its values in the ground field. -/
private theorem fixed_embedding {K : Type} [Field K] (f : K →+* L)
    (h : ∀ (σ : L ≃ₐ[ℚ] L) (x : K), σ (f x) = f x) :
    ∃ g : K →+* ℚ, (algebraMap ℚ L).comp g = f := by
  have hfixed (x : K) : ∃ a : ℚ, algebraMap ℚ L a = f x :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (f x)).mpr fun σ => h σ x
  choose g hg using hfixed
  have hi := (algebraMap ℚ L).injective
  let v : K →+* ℚ :=
    { toFun := g
      map_zero' := hi (by rw [hg,map_zero,map_zero])
      map_one' := hi (by rw [hg,map_one,map_one])
      map_add' := fun a b => hi (by rw [hg,map_add,map_add,hg,hg])
      map_mul' := fun a b => hi (by rw [hg,map_mul,map_mul,hg,hg]) }
  exact ⟨v,RingHom.ext hg⟩

/-- A scheme-valued point fixed under a Galois group descends to the rationals. -/
theorem rational (q : Geometric L W) (h : ∀ σ, conjugate σ q = q) :
    ∃ t : rationalBase ⟶ W, changeField L t = q := by
  obtain ⟨⟨x,f⟩,rfl⟩ := (Scheme.SpecToEquivOfField L W).symm.surjective q
  have hf (σ : L ≃ₐ[ℚ] L) :
      f ≫ CommRingCat.ofHom σ.toAlgHom.toRingHom = f := by
    have hh := h σ
    simp only [conjugate,Scheme.SpecToEquivOfField_symm_apply,← Spec.map_comp_assoc] at hh
    have he : (⟨x,f ≫ CommRingCat.ofHom σ.toAlgHom.toRingHom⟩ :
        Σ y, W.residueField y ⟶ CommRingCat.of L) = ⟨x,f⟩ :=
      (Scheme.SpecToEquivOfField L W).symm.injective hh
    exact eq_of_heq (Sigma.mk.inj he).2
  obtain ⟨g,hg⟩ := fixed_embedding f.hom (fun σ z =>
    congrArg (fun t : W.residueField x ⟶ CommRingCat.of L => t z) (hf σ))
  let t := CommRingCat.ofHom g
  have he : t ≫ CommRingCat.ofHom (algebraMap ℚ L) = f := CommRingCat.hom_ext hg
  refine ⟨Spec.map t ≫ W.fromSpecResidueField x,?_⟩
  rw [changeField,← Spec.map_comp_assoc,he]
  rfl

omit [IsGalois ℚ L] in
/-- Every rational point is fixed after extension of scalars. -/
theorem fixed (σ : L ≃ₐ[ℚ] L) (q : rationalBase ⟶ W) :
    conjugate σ (changeField L q) = changeField L q := by
  have he : CommRingCat.ofHom (algebraMap ℚ L) ≫ CommRingCat.ofHom σ.toAlgHom.toRingHom =
      CommRingCat.ofHom (algebraMap ℚ L) := CommRingCat.hom_ext (RingHom.ext σ.commutes)
  rw [conjugate,changeField,← Spec.map_comp_assoc,he]

end Descent

open Descent

variable {P Ω L : Type} {n : ℕ} [Field L] [Algebra ℚ L]
  {R : Residues P n} {F : Fibres R L Ω} {G : Subgroup (Perm (Fin n))} {W : Scheme.{0}}

/-- The geometric quotient is supplied by its map on ordered geometric points,
equivariance, and the description of the fibres on the distinct locus. -/
structure OrderingQuotient (F : Fibres R L Ω) (G : Subgroup (Perm (Fin n))) (W : Scheme.{0}) where
  value : (Fin n → Ω) → Geometric L W
  invariant : ∀ v, ∀ a ∈ G, value (v ∘ a) = value v
  separate : ∀ v w, Function.Injective v → Function.Injective w → value v = value w →
    ∃ a ∈ G, w = v ∘ a
  equivariant : ∀ σ v, value (F.conjugate σ ∘ v) = conjugate σ (value v)

namespace OrderingQuotient

variable (Q : OrderingQuotient F G W)

/-- The geometric image on the quotient is the class of the closed point's
n distinct conjugates. -/
def Represents (x : P) (q : rationalBase ⟶ W) : Prop :=
  ∃ v : Fin n → Ω, Function.Injective v ∧
    (∀ i, ∃ f, v i = F.point x f) ∧ changeField L q = Q.value v

theorem unique (hn : 0 < n) {x y : P} {q : rationalBase ⟶ W}
    (hx : Q.Represents x q) (hy : Q.Represents y q) : x = y := by
  obtain ⟨v,hv,hx',hx⟩ := hx
  obtain ⟨w,hw,hy',hy⟩ := hy
  obtain ⟨a,_,rfl⟩ := Q.separate v w hv hw (hx.symm.trans hy)
  let j : Fin n := ⟨0,hn⟩
  obtain ⟨f,hf⟩ := hx' (a j)
  obtain ⟨g,hg⟩ := hy' j
  exact F.separate _ _ f g (hf.symm.trans hg)

/-- Conversely a rational point representing an irreducible cycle
forces containment of its Galois action in a conjugate of G. -/
theorem admitted [IsAlgClosed L] {x : P} {q : rationalBase ⟶ W}
    (h : Q.Represents x q) : R.Admitted L G x := by
  obtain ⟨v,hv,hv',he⟩ := h
  choose f hf using hv'
  let a : Fin n → Fin n := fun i => (R.labels L x).symm (f i)
  have ha (i) : F.point x (R.labels L x (a i)) = v i := by rw [hf]; simp only [a,apply_symm_apply]
  have hi : Function.Injective a := by
    intro i j hij
    apply hv
    rw [← ha i,← ha j,hij]
  let θ : Perm (Fin n) := Equiv.ofBijective a hi.bijective_of_finite
  have hθ (i) : F.point x (R.labels L x (θ i)) = v i := ha i
  refine ⟨θ,fun σ => ?_⟩
  let τ := θ⁻¹ * R.action x σ * θ
  have hvτ : v ∘ τ = F.conjugate σ ∘ v := by
    funext i
    have cancel (j : Fin n) : θ (θ⁻¹ j) = j := θ.apply_symm_apply j
    simp only [Function.comp_apply,← hθ,τ,Perm.mul_apply,cancel,F.equivariant,R.act_labels]
  have hh : Q.value v = Q.value (v ∘ τ) := by
    rw [hvτ,Q.equivariant,← he,Descent.fixed]
  obtain ⟨g,hg,hτ⟩ := Q.separate v (v ∘ τ) hv (hv.comp τ.injective) hh
  have heq : τ = g := Equiv.ext fun i => hv (congrFun hτ i)
  change τ ∈ G
  rw [heq]
  exact hg

variable [IsAlgClosed L] [IsGalois ℚ L]

theorem represents (x : P) (hx : R.Admitted L G x) :
    ∃ q : rationalBase ⟶ W, Q.Represents x q := by
  obtain ⟨S,hS⟩ := F.order G x hx
  obtain ⟨v,hv,he⟩ := S.property.1
  have hm : v ∈ S.val := by
    rw [he]
    exact ⟨1,G.one_mem,rfl⟩
  have hfixed (σ : L ≃ₐ[ℚ] L) : conjugate σ (Q.value v) = Q.value v := by
    have hσ := S.property.2 σ v hm
    rw [he] at hσ
    obtain ⟨a,ha,he'⟩ := hσ
    rw [← Q.equivariant,he',Q.invariant v a ha]
  obtain ⟨q,hq⟩ := Descent.rational _ hfixed
  exact ⟨q,v,hv,hS v hm,hq⟩

/-- The admissible closed points inject into actual rational scheme points
of the quotient. No transitivity of the full subgroup is needed here. -/
theorem injection (hn : 0 < n) :
    ∃ q : {x // R.Admitted L G x} ↪ (rationalBase ⟶ W), ∀ x, Q.Represents x.val (q x) := by
  choose q hq using fun x : {x // R.Admitted L G x} => Q.represents x.val x.property
  refine ⟨⟨q,?_⟩,hq⟩
  intro x y e
  exact Subtype.ext (Q.unique hn (hq x) (e.symm ▸ hq y))

theorem represents_iff (x : P) :
    (∃ q, Q.Represents x q) ↔ R.Admitted L G x :=
  ⟨fun ⟨_,h⟩ => Q.admitted h,Q.represents x⟩

end OrderingQuotient

end BeyondBox.NewDiscriminant
