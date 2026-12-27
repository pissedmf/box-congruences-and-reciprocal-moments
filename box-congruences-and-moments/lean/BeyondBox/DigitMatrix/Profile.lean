module

public import BeyondBox.DigitMatrix.Projection
public import BeyondBox.DigitMatrix.Digits

/-!
# Adapted bases for the frequency profile
-/

@[expose] public section

noncomputable section

open Finset Module Submodule
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {m J : ℕ}

/-- At threshold `j`, retain the span of vectors with small scalar product. -/
def profile (S : Finset (Fin m → ℝ)) (B : ℝ) (ξ : Fin m → ℝ) (j : Fin J) :
    Submodule ℝ (Fin m → ℝ) :=
  span ℝ {v | v ∈ S ∧ |v ⬝ᵥ ξ| ≤ Real.exp (B * (j.val : ℝ))}

/-- Every small scalar product puts the actual column in the designated space. -/
theorem V_mem_profile {D : Type*} [Fintype D] {n : ℕ} (v : D ↪ ℝ) (dif : Bool)
    (w : Fin m → Fin n → D) (k : Fin n) (ξ : Fin m → ℝ) (B : ℝ) (j : Fin J)
    (h : |V v dif w k ⬝ᵥ ξ| ≤ Real.exp (B * (j.val : ℝ))) :
    V v dif w k ∈ profile (dictionary m v) B ξ j :=
  subset_span ⟨V_mem_dictionary v dif w k, h⟩

theorem profile_monotone (S : Finset (Fin m → ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (ξ : Fin m → ℝ) : Monotone (profile (J := J) S B ξ) := by
  intro i j hij
  apply span_mono
  intro v hv
  exact ⟨hv.1, hv.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hij) hB))⟩

/-- All possible rows of the coordinate changes, uniformly over frequencies. -/
def rowSet (S : Finset (Fin m → ℝ)) : Finset (Fin m → ℝ) :=
  S ∪ univ.image (Pi.basisFun ℝ (Fin m))

private def level (S : Finset (Fin m → ℝ)) (B : ℝ) (ξ : Fin m → ℝ)
    (j : Fin (J + 1)) : Set (Fin m → ℝ) :=
  {v | (v ∈ S ∧ |v ⬝ᵥ ξ| ≤ Real.exp (B * (j.val : ℝ))) ∨
    (j.val = J ∧ v ∈ Set.range (Pi.basisFun ℝ (Fin m)))}

private theorem level_mono (S : Finset (Fin m → ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (ξ : Fin m → ℝ) : Monotone (level (J := J) S B ξ) := by
  intro i j hij v hv
  rcases hv with hv | hv
  · exact Or.inl ⟨hv.1, hv.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hij) hB))⟩
  exact Or.inr ⟨by omega, hv.2⟩

private theorem level_first (S : Finset (Fin m → ℝ)) (B : ℝ) (ξ : Fin m → ℝ)
    (j : Fin J) : level S B ξ j.castSucc = {v | v ∈ S ∧
      |v ⬝ᵥ ξ| ≤ Real.exp (B * (j.val : ℝ))} := by
  ext v
  simp [level, j.isLt.ne]

private theorem level_last_span (S : Finset (Fin m → ℝ)) (B : ℝ) (ξ : Fin m → ℝ) :
    span ℝ (level S B ξ (Fin.last J)) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℝ (Fin m)).span_eq]
  exact span_mono (fun v hv => Or.inr ⟨rfl, hv⟩)

private theorem adapted_sets (S : Finset (Fin m → ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (ξ : Fin m → ℝ) : ∃ T : Fin (J + 1) → Set (Fin m → ℝ), Monotone T ∧
      ∀ j, T j ⊆ level S B ξ j ∧ LinearIndepOn ℝ id (T j) ∧
        span ℝ (T j) = span ℝ (level S B ξ j) := by
  refine monotone_selection (fun (j : Fin (J + 1)) (t : Set (Fin m → ℝ)) =>
    t ⊆ level S B ξ j ∧ LinearIndepOn ℝ id t ∧ span ℝ t = span ℝ (level S B ξ j)) ?_ ?_
  · intro j
    obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent ℝ (level S B ξ j)
    exact ⟨t, ht, hi, he⟩
  intro i j hij s hs
  obtain ⟨t, hts, hst, hsp, hli⟩ := exists_linearIndepOn_id_extension hs.2.1
    (hs.1.trans (level_mono S hB ξ hij))
  exact ⟨t, hst, hts, hli, le_antisymm (span_mono hts) (span_le.mpr hsp)⟩

/-- A basis whose rows that lie in each level span precisely that level, and
are among its defining vectors. -/
theorem adapted_basis (S : Finset (Fin m → ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (ξ : Fin m → ℝ) :
    ∃ b : Fin m → Fin m → ℝ, (∀ i, b i ∈ rowSet S) ∧ LinearIndependent ℝ b ∧
      (∀ i, |b i ⬝ᵥ ξ| ≤ Real.exp (B * J) ∨ ∃ k, b i = Pi.basisFun ℝ (Fin m) k) ∧
      ∀ j : Fin J, (span ℝ (b '' {i | b i ∈ profile S B ξ j}) = profile S B ξ j) ∧
        (∀ i, b i ∈ profile S B ξ j → |b i ⬝ᵥ ξ| ≤ Real.exp (B * (j.val : ℝ))) := by
  obtain ⟨T, hT, hs⟩ := adapted_sets (J := J) S hB ξ
  let L := T (Fin.last J)
  have hL : L ⊆ (rowSet S : Set (Fin m → ℝ)) := by
    intro v hv
    rcases (hs (Fin.last J)).1 hv with h | h
    · exact mem_union_left _ h.1
    obtain ⟨k, hk⟩ := h.2
    exact mem_union_right _ (mem_image.mpr ⟨k, mem_univ _, hk⟩)
  let := ((rowSet S).finite_toSet.subset hL).fintype
  have hLi := (hs (Fin.last J)).2.1
  have hcard : Fintype.card (Fin m) = Fintype.card L := by
    rw [← Set.toFinset_card L, ← finrank_span_set_eq_card (show LinearIndepOn ℝ id L from hLi)]
    unfold L
    rw [(hs _).2.2, level_last_span, finrank_top, finrank_pi]
  let e := Fintype.equivOfCardEq hcard
  let b : Fin m → Fin m → ℝ := fun i => (e i).val
  have hb : LinearIndependent ℝ b :=
    (show LinearIndependent ℝ ((↑) : L → Fin m → ℝ) from hLi).comp e e.injective
  refine ⟨b, fun i => hL (e i).property, hb, ?_, ?_⟩
  · intro i
    rcases (hs (Fin.last J)).1 (e i).property with h | h
    · exact Or.inl h.2
    obtain ⟨k, hk⟩ := h.2
    exact Or.inr ⟨k, hk.symm⟩
  intro j
  let A := {i | b i ∈ T j.castSucc}
  have hA : b '' A = T j.castSucc := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    intro hv
    have hvL : v ∈ L := hT (Fin.le_last j.castSucc) hv
    obtain ⟨i, hi⟩ := e.surjective ⟨v, hvL⟩
    have hbi : b i = v := congrArg Subtype.val hi
    exact ⟨i, show b i ∈ T j.castSucc from hbi.symm ▸ hv, hbi⟩
  have hp : span ℝ (b '' A) = profile S B ξ j := by
    rw [hA, (hs _).2.2, level_first]
    rfl
  have he : {i | b i ∈ profile S B ξ j} = A := by
    ext i
    rw [← hp]
    exact ⟨fun hi => Classical.byContradiction fun h => hb.notMem_span_image h hi,
      fun hi => subset_span (Set.mem_image_of_mem b hi)⟩
  refine ⟨by rw [he, hp], ?_⟩
  intro i hi
  have ha : i ∈ A := by rw [← he]; exact hi
  have hv := (hs j.castSucc).1 ha
  rw [level_first] at hv
  exact hv.2

end BeyondBox.DigitMatrix
