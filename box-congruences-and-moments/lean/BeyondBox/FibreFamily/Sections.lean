module

public import BeyondBox.FibreFamily.Finite
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Generic coordinates, filtered polynomial sections and common denominators
-/

@[expose] public section

noncomputable section

open Finset Module MvPolynomial IntermediateField BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {F K ι J : Type} [Field F] [Field K] [Algebra F K]

def piece (F : Type) [Field F] [Algebra F K] (x : ι → K) (n : ℕ) : Submodule F K :=
  (restrictTotalDegree ι F n).map (aeval x).toLinearMap

instance finite_piece [Finite ι] (x : ι → K) (n : ℕ) : Module.Finite F (piece F x n) :=
  Module.Finite.map _ _

theorem in_piece (x : ι → K) (n : ℕ) (a : K) :
    a ∈ piece F x n ↔ ∃ p : MvPolynomial ι F, p.totalDegree ≤ n ∧ aeval x p = a := by
  simp only [piece,Submodule.mem_map,mem_restrictTotalDegree,AlgHom.toLinearMap_apply]

theorem represented (x : ι → K) (a : K) (h : a ∈ adjoin F (Set.range x)) :
    ∃ p q : MvPolynomial ι F, aeval x q ≠ 0 ∧ a = aeval x p / aeval x q := by
  by_cases hz : a = 0
  · exact ⟨0,1,by rw [map_one]; exact one_ne_zero,by rw [hz,map_zero,zero_div]⟩
  obtain ⟨p,q,hq⟩ := (mem_adjoin_range_iff _ _ _).mp h
  refine ⟨p,q,fun h₀ => hz ?_,hq⟩
  rw [hq,h₀,div_zero]

theorem common_denominator (F : Type) [Field F] [Algebra F K] (x : ι → K)
    {n : ℕ} (a : Fin n → K) (h : ∀ i, a i ∈ adjoin F (Set.range x)) :
    ∃ c : K, c ≠ 0 ∧ ∃ u, ∀ i, c * a i ∈ piece F x u := by
  choose p q hq he using fun i => represented x _ (h i)
  let w (i) := p i * ∏ j ∈ univ.erase i, q j
  refine ⟨aeval x (∏ i, q i),?_,univ.sup (fun i => (w i).totalDegree),fun i => ?_⟩
  · rw [map_prod]
    exact prod_ne_zero_iff.mpr (fun i _ => hq i)
  apply (in_piece _ _ _).mpr
  refine ⟨w i,le_sup (f := fun j => (w j).totalDegree) (mem_univ i),?_⟩
  dsimp only [w]
  rw [← mul_prod_erase _ _ (mem_univ i),map_mul,map_mul,he,mul_right_comm (aeval x (q i)),
    mul_div_cancel₀ _ (hq i)]

variable {P : Subfield K} [Algebra F P] [IsScalarTower F P K] {S : Submodule P K}

theorem piece_multiply (x : ι → K) (y : J → P) (f : J → ι)
    (h : ∀ j, (y j : K) = x (f j)) (t u : ℕ)
    (a : P) (ha : a ∈ piece F y t) (b : K) (hb : b ∈ piece F x u) :
    (a:K) * b ∈ piece F x (t+u) := by
  obtain ⟨p,hp,rfl⟩ := (in_piece _ _ _).mp ha
  obtain ⟨q,hq,rfl⟩ := (in_piece _ _ _).mp hb
  apply (in_piece _ _ _).mpr
  refine ⟨rename f p * q,(totalDegree_mul _ _).trans
    (Nat.add_le_add ((totalDegree_rename_le _ _).trans hp) hq),?_⟩
  rw [map_mul,aeval_rename]
  have he : (IsScalarTower.toAlgHom F P K) ∘ y = x ∘ f := funext h
  rw [← he]
  exact congrArg (fun z => z * aeval x q)
    (MvPolynomial.comp_aeval_apply y (IsScalarTower.toAlgHom F P K) p).symm

def hilbert [Finite ι] [Finite J] (x : ι → K) (y : J → P) (f : J → ι)
    (h : ∀ j, (y j : K) = x (f j)) (hs : ∀ a ∈ S, a ∈ adjoin F (Set.range x))
    {d : ℕ} (hg : Profile (fun t => finrank F (piece F y t))
      (fun t => finrank F (piece F x t)) d) : Hilbert S d where
  F := F
  coordinates := piece F y
  sections := piece F x
  multiply := piece_multiply x y f h
  clear _ a := common_denominator F x (fun i => (a i : K)) (fun i => hs _ (a i).property)
  growth := hg

end BeyondBox.FibreFamily
