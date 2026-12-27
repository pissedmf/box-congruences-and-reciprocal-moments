module

public import BeyondBox.MovingSupports.Barthe
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Uniform radial isotropy from the real basis polytope criterion
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped Classical

namespace BeyondBox.MovingSupports

/-- Barthe's radial isotropic position theorem, restricted to equal weights
and strict proper rank inequalities. The vectors are real unit vectors.
See Artstein-Avidan, Kaplan and Sharir, *On radial isotropic position*,
arXiv:2005.04918, Section 2, Lemma 2.6 and Proposition 2.7. -/
def UniformBarthe : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (k : ℕ), 0 < k → ∀ v : A → Fin k → ℝ,
    (∀ x, pair (v x) (v x) = 1) →
    Submodule.span ℝ (Set.range v) = ⊤ →
    (∀ T : Finset A, T.Nonempty → T ≠ univ →
      k * T.card < finrank ℝ (Submodule.span ℝ (v '' (T : Set A))) * Fintype.card A) →
    ∃ (g : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) (c : A → ℝ),
    let u := fun x ↦ c x • g (v x)
    (∀ x, pair (u x) (u x) = 1) ∧
    ∀ z, pair z z = 1 → (∑ x, pair (u x) z ^ 2) = (Fintype.card A : ℝ)/k

variable {A : Type} [Fintype A] {k : ℕ}

private def realRows : (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℝ) where
  toFun x j := x j
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp [Rat.smul_def]

private theorem normalize (x : Fin k → ℚ) (hx : x ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ pair (c • realRows x) (c • realRows x) = 1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have hj' : realRows x j ≠ 0 := by
    change (x j : ℝ) ≠ 0
    exact_mod_cast (show x j ≠ 0 from hj)
  let y := realRows x
  have hpos : 0 < pair y y := sum_pos' (fun _ _ ↦ mul_self_nonneg _)
    ⟨j,mem_univ _,mul_self_pos.mpr hj'⟩
  let c := (Real.sqrt (pair y y))⁻¹
  refine ⟨c,by unfold c; positivity,?_⟩
  calc
    _ = c^2 * pair y y := by
      unfold pair
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by simp [y]; ring
    _ = 1 := by unfold c; rw [inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']

private theorem large_subset_spans (u : A → Fin k → ℚ)
    (hs : ∀ L : (Fin k → ℚ) →ₗ[ℚ] ℚ, L ≠ 0 →
      k * (univ.filter (fun x ↦ L (u x) = 0)).card < Fintype.card A)
    (c : A → ℝ) (hc : ∀ x, c x ≠ 0) (T : Finset A)
    (hT : Fintype.card A ≤ k * T.card) :
    Submodule.span ℝ ((fun x ↦ c x • realRows (u x)) '' (T : Set A)) = ⊤ := by
  let W := Submodule.span ℝ ((fun x ↦ c x • realRows (u x)) '' (T : Set A))
  let V := (W.restrictScalars ℚ).comap realRows
  have h (x : Fin k → ℚ) : x ∈ V := by
    by_contra hn
    obtain ⟨L,hL,hker⟩ := Submodule.exists_le_ker_of_notMem hn
    have hsub : T ⊆ univ.filter (fun i ↦ L (u i) = 0) := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _,LinearMap.mem_ker.mp (hker ?_)⟩
      have hm : c i • realRows (u i) ∈ W := Submodule.subset_span ⟨i,hi,rfl⟩
      change realRows (u i) ∈ W
      simpa only [inv_smul_smul₀ (hc i)] using W.smul_mem (c i)⁻¹ hm
    have hne : L ≠ 0 := fun he ↦ hL (by rw [he]; rfl)
    exact (hs L hne).not_ge (hT.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))
  apply top_unique
  intro z _
  have he : z = ∑ i, z i • (Pi.single i 1 : Fin k → ℝ) := by
    ext i
    simp [Pi.single_apply]
  rw [he]
  refine W.sum_mem fun i _ ↦ W.smul_mem _ ?_
  have hm : realRows (Pi.single i 1) ∈ W := h _
  have hh : realRows (Pi.single i 1 : Fin k → ℚ) = (Pi.single i 1 : Fin k → ℝ) := by
    ext j
    by_cases hji : j = i <;> simp [realRows,hji]
  rwa [hh] at hm

/-- Every indexed subset is either small enough for the strict rank
inequality already at rank one, or it spans the whole real space. -/
theorem UniformBarthe.specialize (hb : UniformBarthe) : Barthe := by
  intro A _ _ k hk u hu hs
  choose a ha hunit using fun i ↦ normalize (u i) (hu i)
  let v (i) := a i • realRows (u i)
  have hfull : Submodule.span ℝ (Set.range v) = ⊤ := by
    have ht : Fintype.card A ≤ k * (univ : Finset A).card := by
      rw [card_univ]
      exact Nat.le_mul_of_pos_left _ hk
    simpa only [v,coe_univ,Set.image_univ] using large_subset_spans u hs a ha univ ht
  have hsub (T : Finset A) (ht : T.Nonempty) (hne : T ≠ univ) :
      k * T.card < finrank ℝ (Submodule.span ℝ (v '' (T : Set A))) * Fintype.card A := by
    by_cases hT : Fintype.card A ≤ k * T.card
    · have he : Submodule.span ℝ (v '' (T : Set A)) = ⊤ :=
        large_subset_spans u hs a ha T hT
      rw [he,finrank_top,Module.finrank_pi,Fintype.card_fin]
      have hlt : T.card < Fintype.card A := by
        rw [← card_univ]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hne⟩)
      exact Nat.mul_lt_mul_of_pos_left hlt hk
    obtain ⟨x,hx⟩ := ht
    let W := Submodule.span ℝ (v '' (T : Set A))
    have hz : v x ≠ 0 := by
      intro hz
      have hh : pair (v x) (v x) = 1 := hunit x
      simp [hz,pair] at hh
    have : Nontrivial W := ⟨⟨⟨v x,Submodule.subset_span ⟨x,hx,rfl⟩⟩,0,
      fun he ↦ hz (congrArg Subtype.val he)⟩⟩
    exact (lt_of_not_ge hT).trans_le (Nat.le_mul_of_pos_left _ (Module.finrank_pos (R := ℝ) (M := W)))
  obtain ⟨g,c,h⟩ := hb A k hk v hunit hfull hsub
  refine ⟨g,fun i ↦ c i * a i,?_⟩
  simpa only [v,radial,realRows,LinearMap.coe_mk,AddHom.coe_mk,map_smul,smul_smul] using h

end BeyondBox.MovingSupports
