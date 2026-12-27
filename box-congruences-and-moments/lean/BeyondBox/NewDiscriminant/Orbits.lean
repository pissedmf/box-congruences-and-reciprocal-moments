module

public import BeyondBox.NewDiscriminant.Comparison
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Normal.Basic

/-!
# Closed points and stable ordering classes for a permutation subgroup
-/

@[expose] public section

noncomputable section

open Equiv
open scoped Classical

namespace BeyondBox.NewDiscriminant


/-- A residue field of the prescribed degree at each closed point. -/
structure Residues (P : Type) (n : ℕ) where
  K : P → Type
  [field : ∀ x, Field (K x)]
  [number : ∀ x, NumberField (K x)]
  degree : ∀ x, Module.finrank ℚ (K x) = n

attribute [instance] Residues.field Residues.number

variable {P : Type} {n s : ℕ}

namespace Residues

variable (R : Residues P n)

def disc (x : P) := (NumberField.discr (R.K x)).natAbs

theorem positive (x : P) : 0 < R.disc x :=
  Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)

theorem logarithm (x : P) :
    Real.log (R.disc x) = Real.log |(NumberField.discr (R.K x) : ℝ)| := by
  rw [disc,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem equal {x y : P} (e : R.K x ≃+* R.K y) : R.disc x = R.disc y :=
  congrArg Int.natAbs (NumberField.discr_eq_discr_of_ringEquiv _ e)

/-- Isomorphism of the actual residue fields gives a key for the
common-field counting problem. -/
def iso : Setoid P where
  r x y := Nonempty (R.K x ≃+* R.K y)
  iseqv := by
    refine ⟨fun _ => ⟨RingEquiv.refl _⟩,?_,?_⟩
    · rintro _ _ ⟨e⟩
      exact ⟨e.symm⟩
    · rintro _ _ _ ⟨e⟩ ⟨f⟩
      exact ⟨e.trans f⟩

def key (x : P) : Quotient R.iso := Quotient.mk R.iso x

theorem key_eq {x y : P} : R.key x = R.key y ↔ Nonempty (R.K x ≃+* R.K y) :=
  Quotient.eq

def fieldDisc : Quotient R.iso → ℕ :=
  Quotient.lift R.disc (by rintro _ _ ⟨e⟩; exact R.equal e)

theorem fieldDisc_pos (k : Quotient R.iso) : 0 < R.fieldDisc k :=
  Quotient.inductionOn k (fun x => R.positive x)

@[simp] theorem fieldDisc_key (x : P) : R.fieldDisc (R.key x) = R.disc x := rfl

theorem shared (x : Fin s → P) (i : Fin s)
    (h : ∀ j, Nonempty (R.K (x j) ≃+* R.K (x i))) :
    Eligible (some i) (R.disc ∘ x) := by
  refine ⟨fun j => R.positive (x j),?_⟩
  rintro t ht j
  obtain rfl := Option.some.inj ht
  obtain ⟨e⟩ := h j
  exact R.equal e

variable (L : Type) [Field L] [Algebra ℚ L] [IsAlgClosed L]

/-- The labels come from the degree via separability over the rationals. -/
def labels (x : P) : Fin n ≃ (R.K x →ₐ[ℚ] L) :=
  (Fintype.equivFinOfCardEq ((AlgHom.card ℚ (R.K x) L).trans (R.degree x))).symm

variable {L}

/-- The permutation of embeddings induced by a ground-field automorphism. -/
def action (x : P) (σ : L ≃ₐ[ℚ] L) : Perm (Fin n) where
  toFun i := (R.labels L x).symm (σ.toAlgHom.comp (R.labels L x i))
  invFun i := (R.labels L x).symm (σ.symm.toAlgHom.comp (R.labels L x i))
  left_inv i := by
    apply (R.labels L x).injective
    simp only [Equiv.apply_symm_apply]
    ext z
    exact σ.symm_apply_apply _
  right_inv i := by
    apply (R.labels L x).injective
    simp only [Equiv.apply_symm_apply]
    ext z
    exact σ.apply_symm_apply _

theorem act_labels (x : P) (σ : L ≃ₐ[ℚ] L) (i : Fin n) :
    R.labels L x (R.action x σ i) = σ.toAlgHom.comp (R.labels L x i) :=
  (R.labels L x).apply_symm_apply _

/-- A monoid homomorphism with the specified action on the labelled embeddings. -/
def representation (L : Type) [Field L] [Algebra ℚ L] [IsAlgClosed L] (x : P) :
    (L ≃ₐ[ℚ] L) →* Perm (Fin n) where
  toFun := R.action x
  map_one' := by
    apply Equiv.ext
    intro i
    apply (R.labels L x).injective
    rw [R.act_labels,Perm.one_apply]
    rfl
  map_mul' σ τ := by
    apply Equiv.ext
    intro i
    apply (R.labels L x).injective
    rw [Perm.mul_apply,R.act_labels,R.act_labels,R.act_labels]
    rfl

/-- On an algebraic closure the permutation action is transitive. -/
theorem transitive [Normal ℚ L] (x : P) (i j : Fin n) :
    ∃ σ : L ≃ₐ[ℚ] L, R.action x σ i = j := by
  let f := R.labels L x i
  let g := R.labels L x j
  let : Algebra (R.K x) L := f.toRingHom.toAlgebra
  let : IsScalarTower ℚ (R.K x) L :=
    IsScalarTower.of_algebraMap_eq (fun t => (f.commutes t).symm)
  let σ : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective (g.liftNormal L) (AlgHom.normal_bijective ℚ L L _)
  refine ⟨σ,(R.labels L x).injective ?_⟩
  rw [R.act_labels]
  ext z
  exact g.liftNormal_commutes L z

/-- The permutation action lands in a conjugate of G. -/
def Admitted (L : Type) [Field L] [Algebra ℚ L] [IsAlgClosed L]
    (G : Subgroup (Perm (Fin n))) (x : P) : Prop :=
  ∃ θ : Perm (Fin n), ∀ σ : L ≃ₐ[ℚ] L, θ⁻¹ * R.action x σ * θ ∈ G

end Residues

/-- The points in a geometric fibre of a closed point are indexed
equivariantly by the embeddings of its residue field. -/
structure Fibres (R : Residues P n) (L Ω : Type) [Field L] [Algebra ℚ L] where
  point : ∀ x, (R.K x →ₐ[ℚ] L) → Ω
  distinct : ∀ x, Function.Injective (point x)
  separate : ∀ x y f g, point x f = point y g → x = y
  conjugate : (L ≃ₐ[ℚ] L) → Ω → Ω
  equivariant : ∀ x f σ, conjugate σ (point x f) = point x (σ.toAlgHom.comp f)

namespace Fibres

variable {R : Residues P n} {L Ω : Type} [Field L] [Algebra ℚ L]
  (F : Fibres R L Ω) (G : Subgroup (Perm (Fin n)))

/-- An orbit of distinct tuples preserved by the absolute Galois action. -/
def Stable :=
  {S : Set (Fin n → Ω) //
    (∃ v : Fin n → Ω, Function.Injective v ∧
      S = {w | ∃ a ∈ G, w = v ∘ (a : Perm (Fin n))}) ∧
    ∀ σ w, w ∈ S → F.conjugate σ ∘ w ∈ S}

variable [IsAlgClosed L]

theorem order (x : P) (hx : R.Admitted L G x) :
    ∃ S : F.Stable G, ∀ w ∈ S.val, ∀ i, ∃ f, w i = F.point x f := by
  obtain ⟨θ,hθ⟩ := hx
  let v : Fin n → Ω := F.point x ∘ R.labels L x ∘ θ
  have hi : Function.Injective v :=
    (F.distinct x).comp ((R.labels L x).injective.comp θ.injective)
  let S := {w | ∃ a ∈ G, w = v ∘ (a : Perm (Fin n))}
  have hs : ∀ σ w, w ∈ S → F.conjugate σ ∘ w ∈ S := by
    rintro σ w ⟨a,ha,rfl⟩
    refine ⟨(θ⁻¹ * R.action x σ * θ) * a,G.mul_mem (hθ σ) ha,?_⟩
    funext i
    have cancel (j : Fin n) : θ (θ⁻¹ j) = j := θ.apply_symm_apply j
    simp only [v,Function.comp_apply,Perm.mul_apply,cancel,
      F.equivariant,R.act_labels]
  refine ⟨⟨S,⟨v,hi,rfl⟩,hs⟩,?_⟩
  rintro w ⟨a,_,rfl⟩ i
  exact ⟨R.labels L x (θ (a i)),rfl⟩

/-- Any choices of the ordering orbits preserve distinctness of closed points. -/
theorem injection (hn : 0 < n) : Nonempty ({x // R.Admitted L G x} ↪ F.Stable G) := by
  choose S hS using fun x : {x // R.Admitted L G x} => F.order G x.val x.property
  refine ⟨⟨S,?_⟩⟩
  intro x y hxy
  obtain ⟨v,_,hv⟩ := (S x).property.1
  have hx : v ∈ (S x).val := by
    rw [hv]
    exact ⟨1,G.one_mem,rfl⟩
  have hy : v ∈ (S y).val := hxy ▸ hx
  obtain ⟨f,hf⟩ := hS x _ hx ⟨0,hn⟩
  obtain ⟨g,hg⟩ := hS y _ hy ⟨0,hn⟩
  exact Subtype.ext (F.separate _ _ f g (hf.symm.trans hg))

end Fibres

end BeyondBox.NewDiscriminant
