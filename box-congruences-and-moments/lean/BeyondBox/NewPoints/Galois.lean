module

public import BeyondBox.NewPoints.Motion
public import BeyondBox.NewPoints.Generic
public import Mathlib.FieldTheory.Galois.Basic

/-!
# The regular symmetric extension of the parameter function field
-/

@[expose] public section

noncomputable section

open Polynomial Equiv BeyondBox.NewPoints.Triangle
open scoped Classical

namespace BeyondBox.NewPoints.Sextic

theorem s3_card : Fintype.card (Perm (Fin 3)) = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

section

variable {K : Type} [Field K] (t : K) [Fact (Irreducible (F t))]

/-- Relabelling the shape gives a new root already in the same field. -/
def relabelRoot (σ : Perm (Fin 3)) : AdjoinRoot (F t) →ₐ[K] AdjoinRoot (F t) :=
  AdjoinRoot.liftAlgHom (F t) (Algebra.ofId _ _) (move σ (generator t)).val
    (show aeval (move σ (generator t)).val (F t) = 0 from by
      rw [fibre_relation,invariant]
      exact generator_relation t)

theorem relabelRoot_value (σ : Perm (Fin 3)) :
    relabelRoot t σ (AdjoinRoot.root (F t)) = (move σ (generator t)).val := by
  exact AdjoinRoot.liftAlgHom_root (F t) (Algebra.ofId _ _) (move σ (generator t)).val
    (by
      change aeval (move σ (generator t)).val (F t) = 0
      rw [fibre_relation,invariant]
      exact generator_relation t)

def changeRoot (σ : Perm (Fin 3)) : AdjoinRoot (F t) ≃ₐ[K] AdjoinRoot (F t) :=
  letI := (data t).1.finite_adjoinRoot
  AlgEquiv.ofBijective (relabelRoot t σ) (relabelRoot t σ).bijective

theorem changeRoot_value (σ : Perm (Fin 3)) :
    changeRoot t σ (AdjoinRoot.root (F t)) = (move σ (generator t)).val :=
  relabelRoot_value t σ

private theorem aut_ext {f g : AdjoinRoot (F t) ≃ₐ[K] AdjoinRoot (F t)}
    (h : f (AdjoinRoot.root (F t)) = g (AdjoinRoot.root (F t))) : f = g := by
  have he : f.toAlgHom = g.toAlgHom := AdjoinRoot.algHom_ext h
  exact AlgEquiv.ext (fun z => DFunLike.congr_fun he z)

/-- Substitution reverses the order of composition. Using the inverse
permutation gives a homomorphism into the field automorphism group. -/
def representation : Perm (Fin 3) →* (AdjoinRoot (F t) ≃ₐ[K] AdjoinRoot (F t)) where
  toFun σ := changeRoot t σ⁻¹
  map_one' := by
    apply aut_ext t
    rw [inv_one,changeRoot_value,move_one]
    rfl
  map_mul' σ τ := by
    apply aut_ext t
    change changeRoot t (σ*τ)⁻¹ (AdjoinRoot.root (F t)) =
      changeRoot t σ⁻¹ (changeRoot t τ⁻¹ (AdjoinRoot.root (F t)))
    rw [changeRoot_value, changeRoot_value, mul_inv_rev, move_mul]
    exact (move_map (changeRoot t σ⁻¹).toAlgHom
      (x := generator t) (y := move σ⁻¹ (generator t)) (changeRoot_value t σ⁻¹) τ⁻¹).symm

theorem degree_six : Module.finrank K (AdjoinRoot (F t)) = 6 :=
  (AdjoinRoot.powerBasis (data t).1.ne_zero).finrank.trans (data t).2

variable [CharZero K]

theorem injective : Function.Injective (representation t) := by
  apply (injective_iff_map_eq_one _).mpr
  intro σ h
  have he : changeRoot t σ⁻¹ (AdjoinRoot.root (F t)) = (generator t).val :=
    DFunLike.congr_fun h _
  rw [changeRoot_value] at he
  exact inv_eq_one.mp (free t σ⁻¹ (Subtype.ext he))

theorem isGalois :
    IsGalois K (AdjoinRoot (F t)) ∧
    Nonempty (Perm (Fin 3) ≃* (AdjoinRoot (F t) ≃ₐ[K] AdjoinRoot (F t))) := by
  let := (data t).1.finite_adjoinRoot
  have hl := Fintype.card_le_of_injective (representation t) (injective t)
  have he := hl.antisymm (AlgEquiv.card_le.trans_eq ((degree_six t).trans s3_card.symm))
  refine ⟨IsGalois.of_card_aut_eq_finrank K _ ?_,⟨MulEquiv.ofBijective (representation t)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨injective t,he⟩)⟩⟩
  rw [Nat.card_eq_fintype_card,← he,s3_card,degree_six]

end

/-- Geometric connectedness and the group persist over any extension
of the characteristic-zero constant field. -/
theorem symmetric_cover (K : Type) [Field K] [CharZero K] :
    let t := (RatFunc.X : RatFunc K)
    letI : Fact (Irreducible (F t)) := ⟨irreducible⟩
    Module.finrank (RatFunc K) (AdjoinRoot (F t)) = 6 ∧
    IsGalois (RatFunc K) (AdjoinRoot (F t)) ∧
    Nonempty (Perm (Fin 3) ≃*
      (AdjoinRoot (F t) ≃ₐ[RatFunc K] AdjoinRoot (F t))) := by
  have : Fact (Irreducible (F (RatFunc.X : RatFunc K))) := ⟨irreducible⟩
  exact ⟨degree_six _,isGalois _⟩

end BeyondBox.NewPoints.Sextic
