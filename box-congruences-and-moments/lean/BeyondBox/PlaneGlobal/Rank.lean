module

public import BeyondBox.FibreFamily.Select

/-!
# Transcendence rank under specialization and finite unions
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

variable {ι J k L F : Type} [Field k] [Field L] [Field F] [Algebra k L] [Algebra k F]

theorem independent_rank {n : ℕ} {x : Fin n → L} (h : AlgebraicIndependent k x) :
    (AlgebraicIndependent.matroid k L).eRk (Set.range x) = n := by
  have hi : (AlgebraicIndependent.matroid k L).Indep (Set.range x) :=
    AlgebraicIndependent.matroid_indep_iff.mpr h.to_subtype_range
  rw [hi.eRk_eq_encard]
  let e := Equiv.ofInjective x h.injective
  let := (Set.finite_range x).fintype
  have he : (Set.range x).ncard = n := by
    rw [← Set.fintypeCard_eq_ncard,← Fintype.card_congr e,Fintype.card_fin]
  rw [← ENat.natCast_toNat (Set.finite_range x).encard_lt_top.ne]
  exact congrArg (fun a : ℕ => (a:ℕ∞)) he

theorem rank_cast (k : Type) [Field k] [Algebra k L] [Finite ι] (x : ι → L) :
    (coordinateRank k x:ℕ∞) = (AlgebraicIndependent.matroid k L).eRk (Set.range x) := by
  apply ENat.natCast_toNat
  exact ((AlgebraicIndependent.matroid k L).eRk_le_encard _).trans_lt
    (Set.finite_range x).encard_lt_top |>.ne

theorem rank_of_free [Finite ι] {x : ι → L} {n : ℕ} (f : Fin n → ι)
    (h : AlgebraicIndependent k (x ∘ f)) : n ≤ coordinateRank k x := by
  apply Nat.cast_le (α := ℕ∞) |>.mp
  rw [rank_cast,← independent_rank h]
  exact (AlgebraicIndependent.matroid k L).eRk_mono (Set.range_comp_subset_range _ _)

/-- Polynomial relations on the more general tuple specialize to the given tuple. -/
def Specializes (k : Type) [Field k] [Algebra k L] [Algebra k F]
    (x : ι → L) (y : ι → F) : Prop :=
  ∀ P : MvPolynomial ι k, aeval x P = 0 → aeval y P = 0

namespace Specializes

variable {x : ι → L} {y : ι → F}

theorem restrict (h : Specializes k x y) (f : J → ι) :
    Specializes k (x ∘ f) (y ∘ f) := by
  intro P
  simpa only [aeval_rename] using h (rename f P)

theorem free (h : Specializes k x y) (hy : AlgebraicIndependent k y) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff_injective_aeval] at hy ⊢
  intro p q he
  apply hy
  rw [← sub_eq_zero,← map_sub]
  apply h
  rw [map_sub,he,sub_self]

theorem rank [Finite ι] (h : Specializes k x y) :
    coordinateRank k y ≤ coordinateRank k x := by
  obtain ⟨f,hf,_⟩ := FibreFamily.select k y (fun _ => True)
  exact rank_of_free f ((h.restrict f).free hf)

end Specializes

theorem sum_rank [Finite ι] [Fintype J] {A : J → Type} [∀ i, Finite (A i)]
    (k : Type) [Field k] [Algebra k L] (x : ι → L) (y : ∀ j, A j → L)
    (h : ∀ i, x i ≠ 0 → ∃ j a, y j a = x i) :
    coordinateRank k x ≤ ∑ j, coordinateRank k (y j) := by
  let M := AlgebraicIndependent.matroid k L
  have hl (s : Finset J) : M.eRk (⋃ j ∈ s, Set.range (y j)) ≤
      ∑ j ∈ s, (coordinateRank k (y j):ℕ∞) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hu : (⋃ a ∈ insert j s, Set.range (y a)) =
          Set.range (y j) ∪ ⋃ a ∈ s, Set.range (y a) := by
        ext z
        simp
      rw [sum_insert hj,hu,rank_cast]
      exact (M.eRk_union_le_eRk_add_eRk _ _).trans (add_le_add le_rfl ih)
  obtain ⟨f,hf,_⟩ := FibreFamily.select k x (fun _ => True)
  apply Nat.cast_le (α := ℕ∞) |>.mp
  rw [Nat.cast_sum,← independent_rank hf]
  apply le_trans (M.eRk_mono _) (hl univ)
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,a,ha⟩ := h _ (hf.ne_zero i)
  exact Set.mem_iUnion₂.mpr ⟨j,mem_univ j,a,ha⟩

end BeyondBox.PlaneGlobal
