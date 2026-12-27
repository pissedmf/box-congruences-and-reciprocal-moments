module

public import BeyondBox.TwistRank.Arithmetic
public import BeyondBox.TwistRank.Membership
public import BeyondBox.TwistParameters.Specialization

/-!
# Specializing arithmetic models with independent pulled-back maps
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter
open scoped Classical

namespace BeyondBox.TwistRank

variable {E A K : Type*} [AddCommGroup E] {r : ℕ} {f : Cubic} {pos : Bool}
  {c : ℝ} {H : Heights E} {m : Model f r pos}

/-- Regular parameters may be restricted to a dense open. The omitted
vectors are confined to a fixed finite set. The selected parameter for
a transported test can vary with the accepted translate. -/
structure Specialization (H : Heights E) (m : Model f r pos) (c : ℝ)
    (twist : A → ℤ) (test : ℝ → Finset A) where
  U : Type
  z : U → ℚ
  scale : U → ℚ
  value : U → ℤ
  sf : ∀ u, Squarefree (value u)
  sign : ∀ u, pos = true → 0 < value u
  equation : ∀ u, m.F.eval (z u) = (value u : ℚ) * (scale u)^2
  regular : ∀ u i, (m.maps i).B.eval (z u) ≠ 0 ∧ (m.maps i).L.eval (z u) ≠ 0 ∧
    (m.maps i).ordinate (z u) (scale u) ≠ 0
  omitted : Finset A
  accepted : ∀ X, ∀ x ∈ test X, x ∉ omitted → ∃ u, value u = twist x ∧
    |(value u : ℝ)| ≤ X ∧ ∀ i, H.canonical (value u) ((m.maps i).abscissa (z u))
      ((m.maps i).ordinate (z u) (scale u)) ≤ c * Real.log X
  height : U → ℝ
  northcott : Tendsto height cofinite atTop
  degree : Matrix (Fin r) (Fin r) ℝ
  nonsingular : degree.det ≠ 0
  gram : U → Matrix (Fin r) (Fin r) ℝ
  bounded : ∀ i j, ∃ B : ℝ, ∀ᶠ u in cofinite, |gram u i j - height u * degree i j| ≤ B
  annihilate : ∀ u, ∀ a : Fin r → ℤ, ∀ n : ℕ, n ≠ 0 →
    n • (∑ i, a i • H.point (value u) ((m.maps i).abscissa (z u))
      ((m.maps i).ordinate (z u) (scale u))) = 0 →
    ∀ i, ∑ j, gram u i j * (a j : ℝ) = 0

namespace Specialization

variable {twist : A → ℤ} {test : ℝ → Finset A} (S : Specialization H m c twist test)

def x (u : S.U) (i : Fin r) := (m.maps i).abscissa (S.z u)
def y (u : S.U) (i : Fin r) := (m.maps i).ordinate (S.z u) (S.scale u)

theorem independent_large :
    ∀ᶠ u in cofinite, independent H (S.value u) (S.x u) (S.y u) := by
  let relation (u : S.U) (a : Fin r → ℤ) := ∃ n : ℕ, n ≠ 0 ∧
    n • (∑ i, a i • H.point (S.value u) (S.x u i) (S.y u i)) = 0
  have hr : ∀ᶠ u in cofinite, ∀ a, relation u a →
      ∀ i, ∑ j, S.gram u i j * (a j : ℝ) = 0 := by
    exact Eventually.of_forall fun u a ⟨n, hn, he⟩ => S.annihilate u a n hn he
  filter_upwards [TwistParameters.specialize S.degree S.nonsingular S.gram
    relation S.northcott S.bounded hr] with u hu
  intro a n hn he i
  exact congrFun (hu a ⟨n,hn,he⟩) i

include S in
theorem errors : ∃ B : Finset ℤ, ∀ X, (test X).image twist ⊆ twists H f r pos c X ∪ B := by
  have hbad : {u | ¬independent H (S.value u) (S.x u) (S.y u)}.Finite :=
    S.independent_large
  refine ⟨S.omitted.image twist ∪ hbad.toFinset.image S.value, ?_⟩
  intro X d hd
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
  by_cases hx : a ∈ S.omitted
  · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hx))
  obtain ⟨u, he, hu, hheight⟩ := S.accepted X a ha hx
  rw [← he]
  by_cases hi : independent H (S.value u) (S.x u) (S.y u)
  · refine mem_union_left _ (mem_twists.mpr ⟨hu,S.x u,S.y u,S.sf u,S.sign u,
      ?_, fun i => (S.regular u i).2.2,hi,hheight⟩)
    exact fun i => (m.maps i).on_twist _ _ _ (S.regular u i).1
      (S.regular u i).2.1 (S.equation u)
  · exact mem_union_right _ (mem_union_right _
      (mem_image_of_mem _ (hbad.mem_toFinset.mpr hi)))

end Specialization

theorem specialization_errors (L : Atlas (Model f r pos) K A ℤ r)
    (h : ∀ m, Specialization H m c (L.chart (L.key m)).twist (L.test m)) :
    FiniteFailure (twists H f r pos c) L.images := by
  intro m
  obtain ⟨B,hB⟩ := (h m).errors
  refine ⟨B,?_⟩
  intro X d hd
  obtain ⟨x,hx,rfl⟩ := label_image.mp hd
  exact label_union.mpr (mem_union.mp (hB X (mem_image_of_mem _ hx)))

end BeyondBox.TwistRank
