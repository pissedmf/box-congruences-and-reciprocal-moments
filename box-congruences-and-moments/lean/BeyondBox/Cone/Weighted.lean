module

public import BoxMoments.Witness.Generators

/-!
# Weighted systems over a parameter ring

A reusable form of the valuation argument of BoxMoments.Witness.
Only stability of the zero locus under scaling is required.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset BoxMoments
open scoped Classical

namespace BeyondBox.Cone

variable {R ι : Type} [CommRing R] [Fintype ι] {K : ℕ}

abbrev Index (ι : Type) (K : ℕ) := ι × Fin K
abbrev Equations (R ι : Type) [CommRing R] (K : ℕ) :=
  Set (MvPolynomial (Index ι K) R)

variable {E : Equations R ι K} {A B : Type*} [CommRing A] [CommRing B]

def Root (E : Equations R ι K) (φ : R →+* A) (a : Index ι K → A) : Prop :=
  ∀ P ∈ E, eval₂Hom φ a P = 0

def scale (a : Index ι K → A) (t : A) (j : Index ι K) :=
  a j * t ^ (j.2.val+1)

def Stable (E : Equations R ι K) : Prop :=
  ∀ (L : Type) [Field L] (φ : R →+* L) (a : Index ι K → L),
    Root E φ a → ∀ t : L, Root E φ (scale a t)

def Admits (E : Equations R ι K) (φ : R →+* A) : Prop :=
  ∃ a, Root E φ a ∧ ∃ j, a j ≠ 0

def Normal (E : Equations R ι K) (φ : R →+* A) : Prop :=
  ∃ a, Root E φ a ∧ ∃ j, a j = 1

variable {φ : R →+* A} {a : Index ι K → A}

omit [Fintype ι] in
theorem commute (g : A →+* B) (P : MvPolynomial (Index ι K) R) :
    g (eval₂Hom φ a P) = eval₂Hom (g.comp φ) (g ∘ a) P :=
  eval₂_comp_left ..

omit [Fintype ι] in
theorem Root.map (h : Root E φ a) (g : A →+* B) : Root E (g.comp φ) (g ∘ a) := by
  intro P hP
  rw [← commute,h P hP,map_zero]

omit [Fintype ι] in
theorem Root.reflect (g : A →+* B) (hg : Function.Injective g)
    (h : Root E (g.comp φ) (g ∘ a)) : Root E φ a := by
  intro P hP
  exact hg ((commute _ _).trans ((h P hP).trans (map_zero g).symm))

theorem integral {L : Type} [Field L] [IsAlgClosed L] (hs : Stable E)
    (V : ValuationSubring L) (ψ : R →+* V) (h : Admits E (V.subtype.comp ψ)) :
    Normal E ψ := by
  obtain ⟨a,ha,hv⟩ := h
  obtain ⟨t,ht,j,hj⟩ := Systems.scale V a hv
  exact ⟨fun i => (⟨_,ht i⟩ : V),Root.reflect V.subtype Subtype.val_injective
    (hs L _ _ ha t), j,Subtype.ext hj⟩

end BeyondBox.Cone
