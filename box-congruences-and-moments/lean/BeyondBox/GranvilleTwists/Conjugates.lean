module

public import BeyondBox.GranvilleTwists.Fields

/-!
# A conjugate-pair presentation of the new-point counting function
-/

@[expose] public section

noncomputable section

open Finset Polynomial OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- A quadratic field is represented by its nontrivial squarefree label. -/
def quadratic (d : ℤ) := Squarefree d ∧ d ≠ 1

/-- For each quadratic field, record the points with their conjugation
action and rational locus. The values on invalid labels have no role. -/
structure CurvePoints where
  Point : ℤ → Type
  conj : ∀ d, Point d → Point d
  rational : ∀ d, Set (Point d)
  involutive : ∀ d, quadratic d → Function.Involutive (conj d)
  fixed : ∀ d, quadratic d → ∀ p, p ∈ rational d ↔ conj d p = p

namespace CurvePoints

variable (C : CurvePoints)

def New : Set ℤ := {d | quadratic d ∧ ∃ p, p ∉ C.rational d}

/-- The unordered pair as a dependent finite set, carrying its label. -/
abbrev Pair := {z : (Σ d, Finset (C.Point d)) //
    quadratic z.1 ∧ ∃ p ∉ C.rational z.1, z.2 = {p,C.conj z.1 p}}

def label (x : C.Pair) := x.val.1

def pair {d : ℤ} (hd : quadratic d) (p : C.Point d) (hp : p ∉ C.rational d) : C.Pair :=
  ⟨⟨d,{p,C.conj d p}⟩,hd,p,hp,rfl⟩

theorem valid (x : C.Pair) : quadratic (C.label x) := x.property.1

theorem pair_card (x : C.Pair) : x.val.2.card = 2 := by
  obtain ⟨p,hp,he⟩ := x.property.2
  have hne : p ≠ C.conj x.val.1 p :=
    fun h ↦ hp ((C.fixed _ x.property.1 p).mpr h.symm)
  rw [he,card_insert_of_notMem (by simpa using hne),card_singleton]

theorem new_of_mem (x : C.Pair) (p : C.Point x.val.1) (hp : p ∈ x.val.2) :
    p ∉ C.rational x.val.1 := by
  obtain ⟨q,hq,he⟩ := x.property.2
  rw [he,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact hq
  intro hr
  have h := (C.fixed _ x.property.1 _).mp hr
  rw [C.involutive _ x.property.1 q] at h
  exact hq ((C.fixed _ x.property.1 _).mpr h.symm)

theorem new_eq_range : C.New = Set.range C.label := by
  ext d
  constructor
  · rintro ⟨hd,p,hp⟩
    exact ⟨C.pair hd p hp,rfl⟩
  rintro ⟨x,rfl⟩
  obtain ⟨p,hp,-⟩ := x.property.2
  exact ⟨C.valid x,p,hp⟩

variable {C} {P : PicardData C.Pair} {f : ℤ[X]} {V : ℝ}

theorem new_without_pencil (S : SymmetricData P C.label) (v : TruncatedHeightInequality)
    (h : IsEmpty P.Pencil) : ∃ r : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
      fields C.New X ≤ K * (1+Real.log X)^r := by
  rw [C.new_eq_range]
  exact no_pencil S v h

theorem new_with_pencil (v : TruncatedHeightInequality) (S : SymmetricData P C.label)
    {i : P.Pencil} (M : PencilModel P C.label i f) (hg : genus f = P.genus)
    (R : RationalData f) (J : SplitInput (R.family v) 2 V) :
    0 < fieldCoefficient f V J.first J.second ∧
    MainTerm (fields C.New) (fieldCoefficient f V J.first J.second)
      (1/((P.genus:ℝ)+1)) := by
  rw [C.new_eq_range]
  exact quadratic_fields v S M hg R J

end CurvePoints

end BeyondBox.GranvilleTwists
