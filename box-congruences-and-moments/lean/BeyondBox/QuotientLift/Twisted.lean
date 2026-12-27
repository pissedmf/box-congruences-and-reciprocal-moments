module

public import BeyondBox.QuotientLift.SignClass
public import BeyondBox.QuotientLift.Moves
public import BeyondBox.Icosahedron.TwistCharacter

/-!
# Continuous signed actions from the explicit twisted family
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open Polynomial IntermediateField Icosahedron

variable {G J I U : Type*} [Group G] [Group J] {q : ΓQ →* J}
variable {D : Coordinates G J I} {C : D.Chart q U} {u : U}

private lemma map_twist (d x y : Qbar) (σ : Qbar →+* Qbar)
    (hd : σ d = d) (hx : σ x = x) (hy : σ y = y) :
    (twistPoly d x y).map σ = twistPoly d x y := by
  simp [twistPoly,twistNumerator,hd,hx,hy,map_ofNat]

/-- All five geometric roots and the continuous signed action are
obtained from a nonbranch value of the explicit descended polynomial. -/
theorem SignClass.root_action (d : SignClass C u) {x y : Qbar}
    (hx : x ∈ C.orbitField u) (hy : y ∈ C.orbitField u)
    (hf : twistBranch (d.α ^ 2) x y ≠ 0) :
    ∃ (R : RootSystem (twistPoly (d.α ^ 2) x y)) (ρ : C.stabilizer u →* FivePerm),
      OpenKernel ρ ∧ (∀ (σ : C.stabilizer u) i, σ.val (R.r i) = R.r (ρ σ i)) ∧
      ∀ σ, Perm.sign (ρ σ) = D.χ (q σ.val) (C.base u) := by
  have hd : (twistPoly (d.α^2) x y).discr ≠ 0 := by
    rw [twistPoly_discr _ _ _ d.nz]
    exact mul_ne_zero (pow_ne_zero 2 d.nz)
      (pow_ne_zero 2 (div_ne_zero hf (mul_ne_zero (by norm_num) (pow_ne_zero 5
        (pow_ne_zero 2 d.nz)))))
  obtain ⟨R⟩ := RootSystem.exists_of_discr (twistPoly_monic _ _ _ d.nz)
    (twistPoly_deg _ _ _ d.nz) hd
  have hfix (σ : C.stabilizer u) : (twistPoly (d.α ^ 2) x y).map
      σ.val.toAlgHom.toRingHom = twistPoly (d.α ^ 2) x y := by
    exact map_twist _ _ _ _ (SignClass.fixed d.square σ) (SignClass.fixed hx σ)
      (SignClass.fixed hy σ)
  obtain ⟨ρ,hc,ha⟩ := R.action hfix
  refine ⟨R,ρ,hc,ha,fun σ ↦ d.sign σ _ ?_⟩
  exact twist_character d.α x y d.nz hf R.r R.prod σ.val.toAlgHom.toRingHom
    (ρ σ) (ha σ) (SignClass.fixed d.square σ) (SignClass.fixed hx σ) (SignClass.fixed hy σ)
end BeyondBox.QuotientLift
