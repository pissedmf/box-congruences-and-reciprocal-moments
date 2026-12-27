module

public import BeyondBox.GranvilleTwists.Conjugates
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Exact torsion over quadratic fields from genus-two modular curves
-/

@[expose] public section

noncomputable section

open Finset OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- The group operation and the order of a point are those of Mathlib's
Weierstrass model. -/
def Supports (K : Type*) [Field K] (m : ℕ) : Prop :=
  ∃ E : WeierstrassCurve.Affine K, E.IsElliptic ∧ ∃ P : E.Point, addOrderOf P = m

def overQuadratic (m : ℕ) {d : ℤ} (hd : quadratic d) : Prop :=
  let _ := nonsplit hd.1 hd.2
  Supports (Quad d) m

def torsionFields (m : ℕ) : Set ℤ := {d | ∃ hd : quadratic d, overQuadratic m hd}

def cuspPairs (C : CurvePoints) (cusp : ∀ d, Set (C.Point d)) : Set C.Pair :=
  {x | ∀ p ∈ x.val.2, p ∈ cusp x.val.1}

/-- The relevant inputs from the modular interpretation of the affine
open of the genus-two modular curve. These are separate from the
hypotheses used in the new-point theorem. -/
structure ModularInterpretation (C : CurvePoints) (m : ℕ) where
  cusp : ∀ d, Set (C.Point d)
  finite : (cuspPairs C cusp).Finite
  rational : ∀ d, quadratic d → C.rational d ⊆ cusp d
  classify : ∀ d, ∀ hd : quadratic d, overQuadratic m hd ↔ ∃ p, p ∉ cusp d

variable {C : CurvePoints} {m : ℕ}

theorem ModularInterpretation.open_labels (M : ModularInterpretation C m) (d : ℤ) :
    d ∈ torsionFields m ↔ ∃ x ∉ cuspPairs C M.cusp, C.label x = d := by
  constructor
  · rintro ⟨hd,h⟩
    obtain ⟨p,hp⟩ := (M.classify d hd).mp h
    have hnew : p ∉ C.rational d := fun hr ↦ hp (M.rational d hd hr)
    refine ⟨C.pair hd p hnew,fun hc ↦ hp (hc p ?_),rfl⟩
    exact mem_insert_self _ _
  rintro ⟨x,hx,rfl⟩
  refine ⟨C.valid x,(M.classify _ (C.valid x)).mpr ?_⟩
  by_contra! h
  exact hx (fun p _ ↦ h p)

theorem ModularInterpretation.asymptotic (M : ModularInterpretation C m)
    {c : ℝ} (h : MainTerm (fields C.New) c (1/3)) :
    MainTerm (fields (torsionFields m)) c (1/3) := by
  rw [C.new_eq_range] at h
  exact after_deletion C.label M.finite M.open_labels (by norm_num) h

/-- Data for the genus-two application. The canonical degree-two
pencil is part of the geometry of the modular curve. -/
structure GenusTwoModel (v : TruncatedHeightInequality) (m : ℕ) where
  curve : CurvePoints
  moduli : ModularInterpretation curve m
  picard : PicardData curve.Pair
  two : picard.genus = 2
  surface : SymmetricData picard curve.label
  f : Polynomial ℤ
  degree : genus f = picard.genus
  pencil : picard.Pencil
  chart : PencilModel picard curve.label pencil f
  data : RationalData f
  V : ℝ
  sieve : SplitInput (data.family v) 2 V

theorem genus_two {v : TruncatedHeightInequality} (D : GenusTwoModel v m) :
    ∃ c : ℝ, 0 < c ∧ MainTerm (fields (torsionFields m)) c (1/3) := by
  obtain ⟨hc,h⟩ := CurvePoints.new_with_pencil v D.surface D.chart D.degree D.data D.sieve
  rw [D.two,show 1/(((2:ℕ):ℝ)+1) = 1/3 by norm_num] at h
  exact ⟨_,hc,D.moduli.asymptotic h⟩

theorem modular_cases (v : TruncatedHeightInequality)
    (models : ∀ m : ℕ, m = 13 ∨ m = 16 ∨ m = 18 → Nonempty (GenusTwoModel v m)) :
    ∀ m : ℕ, m = 13 ∨ m = 16 ∨ m = 18 →
      ∃ c : ℝ, 0 < c ∧ MainTerm (fields (torsionFields m)) c (1/3) :=
  fun _ hm ↦ genus_two (models _ hm).some

end BeyondBox.GranvilleTwists
