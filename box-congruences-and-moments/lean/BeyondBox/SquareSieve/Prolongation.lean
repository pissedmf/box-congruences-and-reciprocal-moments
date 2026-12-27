module

public import BeyondBox.SquareSieve.Integral
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Reading the root action in the chosen absolute valuation subring
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron SquareAlgebra IsLocalRing

variable {A : ValuationSubring ClosureQ} {x : Triple} {g : GQ}

structure Lift (A : ValuationSubring ClosureQ) (g : GQ) (σ : A →+* A) : Prop where
  compatible : ∀ a, algebraMap A ClosureQ (σ a) = g (algebraMap A ClosureQ a)
  inertial : ∀ a, IsLocalRing.residue A (σ a) = IsLocalRing.residue A a

theorem lift_of_mem (h : g ∈ absoluteInertia A) : ∃ σ : A →+* A, Lift A g σ := by
  obtain ⟨γ,hγ,rfl⟩ := h
  refine ⟨(MulSemiringAction.toRingAut (A.decompositionSubgroup ℚ) A γ).toRingHom,
    fun _ => rfl,?_⟩
  intro a
  have he := MonoidHom.mem_ker.mp hγ
  exact DFunLike.congr_fun he (IsLocalRing.residue A a)

namespace Labels

variable (L : Labels x)

theorem scaled_lift (hd : 0 < x.1) (A : ValuationSubring ClosureQ) (i : Fin 5) :
    ∃ y : A, scaled (x.1 : A) x.2.1 x.2.2 y = 0 ∧
      algebraMap A ClosureQ y = (x.1 : ClosureQ) * L.root i := by
  let z := (x.1 : ClosureQ) * L.root i
  let f := scaledPoly (x.1 : A) x.2.1 x.2.2
  have hx : (poly ClosureQ x).eval (L.root i) = 0 :=
    (mem_roots (show poly ClosureQ x ≠ 0 from (fPoly_monic _ _).ne_zero)).mp
      ((L.roots _).mpr ⟨i,rfl⟩)
  rw [poly,eval_fPoly,axisU,axisV] at hx
  have hd' : (x.1 : ClosureQ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : aeval z f = 0 := by
    unfold f z
    rw [← eval_map_algebraMap,map_scaled,map_intCast,map_intCast,map_intCast,
      eval_scaled,scaled_eq _ _ _ _ hd',mul_div_cancel_left₀ _ hd',hx,mul_zero]
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral A z from ⟨f,monic_scaled _ _ _,he⟩)
  refine ⟨y,?_,hy⟩
  rw [← hy,← eval_map_algebraMap,eval_map_apply] at he
  exact (IsFractionRing.injective A ClosureQ) (by
    rw [map_zero,← eval_scaled]
    exact he)

include L in
theorem split_above (hd : 0 < x.1) (A : ValuationSubring ClosureQ) :
    (scaledPoly (x.1 : A) x.2.1 x.2.2).Splits := by
  choose r hr he using L.scaled_lift hd A
  have hi : Function.Injective r := by
    intro i j h
    have hd' : (x.1 : ClosureQ) ≠ 0 := by exact_mod_cast hd.ne'
    apply L.injective
    apply mul_left_cancel₀ hd'
    rw [← he,← he,h]
  let f := scaledPoly (x.1 : A) x.2.1 x.2.2
  have hs : univ.image r ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    rw [Multiset.mem_toFinset,mem_roots (show f ≠ 0 from (monic_scaled _ _ _).ne_zero),
      IsRoot]
    exact (eval_scaled _ _ _ _).trans (hr i)
  have hc := (card_le_card hs).trans (Multiset.toFinset_card_le _)
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hc
  rw [splits_iff_card_roots]
  exact le_antisymm (card_roots' _) ((scaledPoly_deg _ _ _).le.trans hc)

theorem ker_iff_scaled (hd : 0 < x.1) {σ : A →+* A} (h : Lift A g σ) :
    g ∈ L.rep.ker ↔ ∀ y : A, scaled (x.1 : A) x.2.1 x.2.2 y = 0 → σ y = y := by
  have hd' : (x.1 : ClosureQ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [L.ker]
  constructor
  · intro fix y hy
    let z := algebraMap A ClosureQ y
    have he : scaled (x.1 : ClosureQ) x.2.1 x.2.2 z = 0 := by
      rw [← eval_scaled] at hy
      have hm := congrArg (algebraMap A ClosureQ) hy
      rw [← eval_map_apply,map_zero,map_scaled,map_intCast,map_intCast,map_intCast,eval_scaled] at hm
      exact hm
    rw [scaled_eq _ _ _ _ hd'] at he
    have hroot : z / (x.1 : ClosureQ) ∈ (poly ClosureQ x).roots := by
      rw [mem_roots (show poly ClosureQ x ≠ 0 from (fPoly_monic _ _).ne_zero), IsRoot,
        poly, eval_fPoly]
      exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hd')
    obtain ⟨i,hi⟩ := (L.roots _).mp hroot
    have hz : z = L.root i * (x.1 : ClosureQ) := ((eq_div_iff hd').mp hi).symm
    apply IsFractionRing.injective A ClosureQ
    rw [h.compatible]
    change g z = z
    rw [hz,map_mul,fix,map_intCast]
  · intro fix i
    obtain ⟨y,hy,he⟩ := L.scaled_lift hd A i
    have hf := h.compatible y
    rw [fix y hy,he,map_mul,map_intCast] at hf
    exact mul_left_cancel₀ hd' hf.symm

end Labels

end BeyondBox.SquareSieve
