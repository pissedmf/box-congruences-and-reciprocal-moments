module

public import BeyondBox.GranvilleTwists.Presentation
public import BeyondBox.GranvilleTwists.CoverCurves

/-!
# Exceptional curves of the symmetric square and its Picard map
-/

@[expose] public section

noncomputable section

open Finset OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- Geometric inputs for the degree-two Abel map. `moving` is the
linear-system description of a positive-dimensional fibre.
`bidegree` is the genus bound from two inequivalent maps of degree two. -/
structure PicardData (A : Type*) where
  genus : ℕ
  high : 2 ≤ genus
  Pic : Type
  cls : A → Pic
  lattice : Lattice (Set.univ : Set Pic)
  Pencil : Type
  fibers : Pencil → Set A
  moving : ∀ x y, x ≠ y → cls x = cls y → ∃ i, x ∈ fibers i
  bidegree : ∀ i j : Pencil, i ≠ j → genus ≤ 1

variable {A : Type*} {D : A → ℤ}

def PicardData.outside (P : PicardData A) : Set A := {x | ∀ i, x ∉ P.fibers i}

theorem PicardData.unique (P : PicardData A) (i j : P.Pencil) : i = j := by
  by_contra h
  have hg := P.high
  have hl := P.bidegree i j h
  omega

theorem PicardData.injective (P : PicardData A) : Set.InjOn P.cls P.outside := by
  intro x hx y _ he
  by_contra h
  obtain ⟨i,hi⟩ := P.moving x y h he
  exact hx i hi

def PicardData.pull (P : PicardData A) : Lattice P.outside where
  rank := P.lattice.rank
  torsion := P.lattice.torsion
  tpos := P.lattice.tpos
  e := P.lattice.e ∘ P.cls
  injective _ hx _ hy h := P.injective hx hy (P.lattice.injective (Set.mem_univ _)
    (Set.mem_univ _) h)
  height := P.lattice.height ∘ P.cls
  L := P.lattice.L
  one := P.lattice.one
  coord x _ := P.lattice.coord (P.cls x) (Set.mem_univ _)

/-- Arithmetic inputs after normalization, on the locus of smooth
points under consideration. The double cover on a non-split component
has reduced branch degree `branch`. -/
structure NormalCurve (P : PicardData A) (D : A → ℤ) (U : Set A) where
  genus : ℕ
  source : ℕ
  branch : ℕ
  high : 2 ≤ source
  split : Prop
  split_iso : split → source = genus
  hurwitz : ¬ split → 2*source + 2 = 4*genus + branch
  constant : genus = 0 → ∀ x ∈ U, ∀ y ∈ U, P.cls x = P.cls y
  faltings : 2 ≤ genus → U.Finite
  elliptic : ¬ split → genus = 1 → 4 < 4*genus + branch →
    ∃ (H : BranchHeights D U) (W : Lattice U),
      Nonempty (BranchModel H Set.Finite) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, W.height x ≤ C*(1+H.ample x)

theorem NormalCurve.count {P : PicardData A} {U : Set A} (N : NormalCurve P D U)
    (hu : U ⊆ P.outside) (hD : ∀ x, D x ≠ 0) (v : TruncatedHeightInequality) :
    CountBound logRate (fun X x ↦ boundedBy X (D x)) U := by
  by_cases hg : 2 ≤ N.genus
  · exact CountBound.finite (N.faltings hg)
  by_cases hz : N.genus = 0
  · refine CountBound.finite (Set.Subsingleton.finite ?_)
    intro x hx y hy
    exact P.injective (hu hx) (hu hy) (N.constant hz x hx y hy)
  have h₁ : N.genus = 1 := by omega
  have h₂ := N.high
  have hns : ¬ N.split := fun hs ↦ by
    have := N.split_iso hs
    omega
  have hbranch := N.hurwitz hns
  obtain ⟨H,W,⟨M⟩,hw⟩ := N.elliptic hns h₁ (by omega)
  obtain ⟨E,hE,h⟩ := H.mordell_weil hD (log_vojta M v) W hw
  refine (h.union (CountBound.finite hE)).mono ?_
  intro x hx
  by_cases he : x ∈ E
  · exact Or.inr he
  · exact Or.inl ⟨hx,he⟩

/-- The symmetric square data outside the degree-two pencil. This
separates the surface instance of Vojta from the fixed curve instances,
the latter supplied in `NormalCurve.elliptic`. -/
structure SymmetricData (P : PicardData A) (D : A → ℤ) where
  nonzero : ∀ x, D x ≠ 0
  H : BranchHeights D P.outside
  proper : Set A → Prop
  model : BranchModel H proper
  comparison : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ P.outside, P.pull.height x ≤ C*(1+H.ample x)
  curves : ∀ E, proper E → ∃ I : Finset (Set A),
    (∀ U ∈ I, U ⊆ P.outside ∧ (U.Finite ∨ Nonempty (NormalCurve P D U))) ∧
    ∀ x ∈ P.outside ∩ E, ∃ U ∈ I, x ∈ U

theorem SymmetricData.off_pencil {P : PicardData A} (S : SymmetricData P D)
    (V : TruncatedHeightInequality) : CountBound logRate boundedBy (D '' P.outside) := by
  obtain ⟨E,hE,h⟩ := S.H.mordell_weil S.nonzero (log_vojta S.model V) P.pull S.comparison
  obtain ⟨I,hI,cover⟩ := S.curves E hE
  have hc : CountBound logRate (fun X x ↦ boundedBy X (D x)) (⋃ U ∈ I, U) := by
    refine CountBound.family I id ?_
    intro U hu
    obtain ⟨ho,hc⟩ := hI U hu
    rcases hc with hf | N
    · exact CountBound.finite hf
    · exact N.some.count ho S.nonzero V
  refine labels_bound D ((h.union hc).mono ?_)
  intro x hx
  by_cases he : x ∈ E
  · obtain ⟨U,hU,hu⟩ := cover x ⟨hx,he⟩
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨U,hU,hu⟩)
  · exact Or.inl ⟨hx,he⟩

theorem no_pencil {P : PicardData A} (S : SymmetricData P D)
    (V : TruncatedHeightInequality) (h : IsEmpty P.Pencil) :
    ∃ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      fields (Set.range D) X ≤ C * (1+Real.log X)^r := by
  refine fields_upper ((S.off_pencil V).mono ?_)
  rintro _ ⟨x,rfl⟩
  exact ⟨x, fun i ↦ isEmptyElim i, rfl⟩

end BeyondBox.GranvilleTwists
