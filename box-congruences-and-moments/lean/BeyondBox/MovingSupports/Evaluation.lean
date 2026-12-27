module

public import BeyondBox.MovingSupports.Interface
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Constructing restriction coordinates from ambient evaluations
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MovingSupports

variable {P J : Type} [Fintype J]

/-- Coordinates for the restriction space, in any rational basis.
The dimension bound H can be the number of ambient monomials. -/
structure Restrictions (F : Set P) (degree : (P → ℚ) → Prop) (H : ℕ) where
  k : ℕ
  pos : 0 < k
  le : k ≤ H
  row : P → Fin k → ℚ
  nonzero : ∀ x ∈ F, row x ≠ 0
  represent : ∀ f, degree f → ∃ L : (Fin k → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ F, f x = L (row x)
  test : ∀ L : (Fin k → ℚ) →ₗ[ℚ] ℚ, L ≠ 0 →
    ∃ f, degree f ∧ (∃ x ∈ F, f x ≠ 0) ∧ ∀ x ∈ F, f x = L (row x)

def Interpolates (T : Finset P) (F : Set P) (degree : (P → ℚ) → Prop) : Prop :=
  ∀ f, degree f → (∀ x ∈ T, f x = 0) → ∀ x ∈ F, f x = 0

/-- Ambient monomial evaluations generate the prescribed test functions. -/
structure Evaluations (v : P → J → ℚ) (degree : (P → ℚ) → Prop) : Prop where
  nonzero : ∀ x, v x ≠ 0
  generate : ∀ f, degree f → ∃ L : (J → ℚ) →ₗ[ℚ] ℚ, ∀ x, f x = L (v x)
  closed : ∀ L : (J → ℚ) →ₗ[ℚ] ℚ, degree (fun x ↦ L (v x))

omit [Fintype J] in
theorem Evaluations.subspace {v : P → J → ℚ} {degree : (P → ℚ) → Prop}
    (h : Evaluations v degree) (F : Set P) (T : Finset P) (ht : ∀ x ∈ T, x ∈ F)
    (he : Interpolates T F degree) :
    Submodule.span ℚ (v '' (T : Set P)) = Submodule.span ℚ (v '' F) := by
  refine le_antisymm (Submodule.span_mono (Set.image_mono fun x hx ↦ ht x hx)) ?_
  let V := Submodule.span ℚ (v '' (T : Set P))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  by_contra hn
  obtain ⟨L,hL,hx'⟩ := LinearMap.exists_extend_of_notMem (0 : V →ₗ[ℚ] ℚ) hn 1
  have hz (y) (hy : y ∈ T) : L (v y) = 0 :=
    LinearMap.congr_fun hL ⟨v y,Submodule.subset_span ⟨y,hy,rfl⟩⟩
  exact one_ne_zero (hx'.symm.trans (he _ (h.closed L) hz x hx))

theorem Evaluations.restrict {v : P → J → ℚ} {degree : (P → ℚ) → Prop}
    (h : Evaluations v degree) {F : Set P} (hf : F.Nonempty) :
    Nonempty (Restrictions F degree (Fintype.card J)) := by
  let V := Submodule.span ℚ (v '' F)
  let k := Module.finrank ℚ V
  let e : V ≃ₗ[ℚ] (Fin k → ℚ) := (Module.finBasis ℚ V).equivFun
  have hv (x) (hx : x ∈ F) : v x ∈ V := Submodule.subset_span ⟨x,hx,rfl⟩
  obtain ⟨x₀,h₀⟩ := hf
  have : Nontrivial V := ⟨⟨⟨v x₀,hv x₀ h₀⟩,0,fun he ↦
    h.nonzero _ (congrArg Subtype.val he)⟩⟩
  let u (x) := if hx : x ∈ F then e ⟨v x,hv x hx⟩ else 0
  have hu (x) (hx : x ∈ F) : u x = e ⟨v x,hv x hx⟩ := by simp [u,hx]
  have hk : k ≤ Fintype.card J := V.finrank_le.trans_eq (Module.finrank_pi ℚ)
  refine ⟨⟨k,Module.finrank_pos,hk,u,?_,?_,?_⟩⟩
  · intro x hx he
    rw [hu x hx] at he
    exact h.nonzero _ (congrArg Subtype.val (e.map_eq_zero_iff.mp he))
  · intro f hf
    obtain ⟨L,hL⟩ := h.generate f hf
    refine ⟨L.comp (V.subtype.comp e.symm.toLinearMap),fun x hx ↦ ?_⟩
    simp [hu x hx,hL x]
  intro L hL
  obtain ⟨g,hg⟩ := (L.comp e.toLinearMap).exists_extend
  refine ⟨fun x ↦ g (v x),h.closed g,?_,?_⟩
  · by_contra! hz
    have hker : V ≤ LinearMap.ker g := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact LinearMap.mem_ker.mpr (hz x hx)
    apply hL
    apply LinearMap.ext
    intro z
    obtain ⟨w,rfl⟩ := e.surjective z
    exact (LinearMap.congr_fun hg w).symm.trans (LinearMap.mem_ker.mp (hker w.property))
  intro x hx
  rw [hu x hx]
  exact LinearMap.congr_fun hg ⟨v x,hv x hx⟩

end BeyondBox.MovingSupports
