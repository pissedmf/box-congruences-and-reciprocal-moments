module

public import BeyondBox.SupportModels.Degrees

/-!
# Restriction and arbitrarily large good residue characteristics
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

open BeyondBox.BaseCase

variable {J ι : Type*} [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] {Λ : Finset (J → ℕ)}
  {S : Scale} {V : Fibre S (Σ j, D j)} {L : Layout ι W Λ}
  {B : Base V} {r K N : ℕ} {G : B.Chart r (L.Slots D)}
  {pairs : FixedPair → Prop}


namespace Restrict

open Relative Pullbacks

variable [Fintype J] {R : Resolution pairs G} {T : Coordinates R.B}
  {Y : Congruence.Ideals L B R T K N} {c : Sections.Dual R.B.dim}
  {Q : Pullbacks.Spread R T c} {θ μ : J → ℝ}

variable {C : Type} [AddCommGroup C] [Module ℝ C] {P : Polarization.Models C}
  {M : Machine R P} {z : ℝ} {X : C} {δ : ℝ}
  {F : Type*} [Field F] {G₀ : Set (F ≃+* F)} {n : J → ℕ}
  {E : ∀ j, Polarization.Bundle P G₀ (Fin (n j))}

/-- The curve restriction and good-reduction inputs. The first slope is
measured on the original curve. One Frobenius bound is needed uniformly in
the characteristic. The maps, including their affine charts and power
indices, are ordinary maps to the target of the original resolution. -/
def Reductions (Y : Congruence.Ideals L B R T K N) (M : Machine R P)
    (X : C) (z : ℝ) (θ μ : J → ℝ) (n : J → ℕ) :=
  ∃ H : ℝ, 0 ≤ H ∧ ∃ᶠ ℓ : ℕ in atTop,
    ∃ c : Sections.Dual R.B.dim, Measures M X z c ∧
    ∃ Q : Pullbacks.Spread R T c, Q.field.p = ℓ ∧
    ∃ h : Good Y Q, ∃ u : J → ℕ → ℝ, (∀ i, u i 0 = μ i) ∧
      (∀ i, Contact.Step ℓ (u i) H) ∧
      ∀ e, Nonempty (Charts h θ (fun i => u i (Q.field.b*e)) n e)

theorem spread (h : Reductions Y M X z θ μ n) (δ : ℝ) :
    Contact.Spread L.Γ L.b θ K N r n δ
      (z * P.power X (M.principal T Y.Z (Height.weight ι δ))) μ := by
  obtain ⟨H,hH,h⟩ := h
  refine ⟨H,hH,h.mono ?_⟩
  rintro ℓ ⟨c,hc,Q,hQ,h,u,hu,ht,hf⟩
  refine ⟨u,hu,ht,Marking.overhead Q.U.profile,(Good.D₀ Y Q).support.card,
    frequently_atTop.mpr ?_⟩
  intro e
  refine ⟨Q.field.b*e,Nat.le_mul_of_pos_left _ Q.field.positive,?_⟩
  obtain ⟨A⟩ := hf e
  have he : (MapSpaces.Original.exponent Q.field e:ℝ) = (ℓ:ℝ)^(Q.field.b*e) := by
    rw [MapSpaces.Original.exponent,Nat.cast_pow,hQ]
  rw [degree Y Q hc δ,← he]
  exact ⟨A.amplified.fibre δ⟩

def Curves (Y : Congruence.Ideals L B R T K N) (M : Machine R P)
    (E : ∀ j, Polarization.Bundle P G₀ (Fin (n j))) (θ : J → ℝ) :=
  ∀ X ∈ P.normalized, ∃ z : ℝ, 0 < z ∧ ∃ μ : J → ℝ, Polarization.Realizes E X z μ ∧
    Reductions Y M X z θ μ n

theorem restriction (h : Curves Y M E θ) (δ : ℝ) :
    Polarization.Restriction E (M.principal T Y.Z (Height.weight ι δ)) L.Γ L.b θ K N r δ := by
  intro X hX
  obtain ⟨z,hz,u,hu,h⟩ := h X hX
  exact ⟨z,hz,u,hu,spread h δ⟩

end Restrict

end BeyondBox.SupportModels
