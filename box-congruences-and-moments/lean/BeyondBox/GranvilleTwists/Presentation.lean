module

public import BeyondBox.GranvilleTwists.Ramification
public import BeyondBox.GranvilleTwists.CoverHeight
public import BoxMoments.Vojta.Specialization

/-!
# From the Box Moments Vojta interface to the two height inputs
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Geometry OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- A geometric realization before the Vojta inequality is applied.
The section map is needed only on the specified locus. Pullback of a
proper closed subset has the stated type of exception, for example
a finite set on a curve. -/
structure HeightModel {A : Type*} (U : Set A) (proper : Set A → Prop)
    (K H : A → ℝ) (S : A → Finset ℕ) where
  pair : FixedPair
  presentation : BoxMoments.Vojta.Presentation pair
  point : ↥U → InteriorPoint pair.π pair.D
  cost : ℝ
  canonical : ∀ x : ↥U, K x.val ≤ pair.hKD (point x) + cost
  ample : ∀ x, pair.hA (point x) ≤ H x.val + cost
  contacts : ∀ x, pair.contacts (point x) ⊆ S x.val
  pull : ∀ Z : Set pair.X, IsClosed Z → Z ≠ Set.univ →
    ∃ E : Set A, proper E ∧ ∀ x : ↥U, x.val ∉ E → pair.point (point x) ∉ Z

variable {A : Type*} {U : Set A} {proper : Set A → Prop}
    {K H : A → ℝ} {S : A → Finset ℕ}

theorem HeightModel.inequality (M : HeightModel U proper K H S) (v : TruncatedHeightInequality)
    (ε : ℚ) (he : 0 < ε) : ∃ E : Set A, proper E ∧ ∃ C : ℝ, ∀ x ∈ U \ E,
      K x ≤ (∑ p ∈ S x, Real.log (p:ℝ)) + (ε:ℝ) * H x + C := by
  obtain ⟨Z,hZ,hp,C,h⟩ := BoxMoments.Vojta.specialize v M.pair M.presentation ε he
  obtain ⟨E,hE,ho⟩ := M.pull Z hZ hp
  refine ⟨E,hE,C+M.cost+ε*M.cost,?_⟩
  intro x hx
  let y : ↥U := ⟨x,hx.1⟩
  have hN : M.pair.count (M.point y) ≤ ∑ p ∈ S x, Real.log (p:ℝ) := by
    refine sum_le_sum_of_subset_of_nonneg (M.contacts y) ?_
    intro p _ _
    by_cases hp : p = 0
    · simp [hp]
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hp)
  have he' : 0 ≤ (ε:ℝ) := by exact_mod_cast he.le
  have hK : K x ≤ M.pair.hKD (M.point y) + M.cost := M.canonical y
  have hA : M.pair.hA (M.point y) ≤ H x + M.cost := M.ample y
  linarith only [hN,hK,h _ (ho y hx.2),mul_le_mul_of_nonneg_left hA he']

abbrev BranchModel {D : A → ℤ} (B : BranchHeights D U) (proper : Set A → Prop) :=
  HeightModel U proper (fun x ↦ B.canonical x + B.boundary x) B.ample B.contacts

theorem log_vojta {D : A → ℤ} {B : BranchHeights D U}
    (M : BranchModel B proper) (v : TruncatedHeightInequality) : LogVojta B proper :=
  M.inequality v

abbrev CoverModel {f : Polynomial ℤ} {k : ℕ} (Y : CoverHeights f k) :=
  HeightModel Set.univ Y.proper Y.canonical Y.ample (fun _ ↦ ∅)

theorem empty_boundary {f : Polynomial ℤ} {k : ℕ} {Y : CoverHeights f k}
    (M : CoverModel Y) (v : TruncatedHeightInequality) : EmptyBoundary Y := by
  intro ε he
  obtain ⟨E,hE,C,h⟩ := M.inequality v ε he
  exact ⟨E,hE,C,fun w hw ↦ by simpa using h w ⟨Set.mem_univ _,hw⟩⟩

end BeyondBox.GranvilleTwists
