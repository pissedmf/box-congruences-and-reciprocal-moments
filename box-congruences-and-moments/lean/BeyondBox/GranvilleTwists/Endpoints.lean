module

public import BeyondBox.GranvilleTwists.Coefficient
public import BeyondBox.GranvilleTwists.PlaneBound
public import BeyondBox.GranvilleTwists.CoverCurves
public import BeyondBox.GranvilleTwists.Presentation
public import BeyondBox.RadicalBound.Family
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Separable

/-!
# The two normalized asymptotics for distinct twists
-/

@[expose] public section

noncomputable section

open Polynomial BeyondBox.GranvilleCount OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- Number of handles on the hyperelliptic model of degree `f.natDegree`. -/
def genus (f : ℤ[X]) := (f.natDegree - 1) / 2

variable {f : ℤ[X]} {V : ℝ}

theorem several_roots (h : 3 ≤ f.natDegree) (hs : (complexForm f).Separable) :
    1 < (complexForm f).roots.toFinset.card := by
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
    ← (IsAlgClosed.splits (complexForm f)).natDegree_eq_card_roots,
    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ))]
  omega

structure IntegralData (f : ℤ[X]) where
  degree : 3 ≤ f.natDegree
  reduced : (complexForm f).Separable
  models : RadicalBound.IntegralModels f
  bound : Plane.UniformPlaneBound f.natDegree

def IntegralData.family (D : IntegralData f) (v : TruncatedHeightInequality) :=
  RadicalBound.integralFamily f D.degree D.models v

theorem accept_all : Part.accept .all = fun _ ↦ True := by funext x; rfl

/-- Count each signed squarefree twist once, with volume normalized by
the actual symmetry family. -/
theorem integral_twists (v : TruncatedHeightInequality) (D : IntegralData f)
    (J : FullInput (D.family v) 1 V) :
    0 < coefficient (IGroup f) 1 f.natDegree 1 V J.rho ∧
    MainTerm (count (IntegralSol f) (fun _ ↦ True))
      (coefficient (IGroup f) 1 f.natDegree 1 V J.rho) (1/(f.natDegree:ℝ)) := by
  let _ : Finite (IGroup f) := finite_iGroup f (by have := D.degree; omega)
  refine ⟨J.positive _ one_pos,?_⟩
  have hc := Plane.integral (several_roots D.degree D.reduced) D.bound
  have h := distinct_transfer (L := D.family v) (integralFamily f) one_pos
    (IntegralSol f) (fun _ ↦ True) ∅ (fun _ h ↦ False.elim (h trivial))
    (integral_iff f) hc J.estimates
  rw [Nat.cast_one,accept_all] at h
  exact h

theorem reduced_rational (hs : (complexForm f).Separable) :
    Squarefree (rationalForm f) := by
  have he : (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  apply Polynomial.Separable.squarefree
  apply (Polynomial.separable_map (Rat.castHom ℂ)).mp
  rwa [rationalForm,Polynomial.map_map,he]

structure RationalData (f : ℤ[X]) where
  degree : 5 ≤ f.natDegree
  reduced : (complexForm f).Separable
  models : RadicalBound.BinaryModels f (RadicalBound.binaryDegree f)
  Y : CoverHeights f (genus f+1)
  cover : CoverModel Y
  curves : Decomposition Y

namespace RationalData

def family (D : RationalData f) (v : TruncatedHeightInequality) :=
  RadicalBound.rationalFamily f D.degree D.models v

theorem finite (D : RationalData f) (v : TruncatedHeightInequality) :
    Finite (RGroup f (RadicalBound.binaryDegree f)) := by
  have hn : f.natDegree ≤ 2*(genus f+1) := (RadicalBound.binaryDegree_bounds D.degree).1
  let L := D.family v
  exact finite_rGroup hn (reduced_rational D.reduced).ne_zero
    (finite_twists L.growth L.radial L.pointwise L.pos L.gap)

theorem asymptotic (D : RationalData f) (v : TruncatedHeightInequality)
    {a : Part} {ρ : ℕ → ℕ → ℝ} (J : CountingInput (D.family v) a 2 V ρ) :
    MainTerm (count (RationalSol f) a.accept)
      (coefficient (RGroup f (RadicalBound.binaryDegree f)) 2 (RadicalBound.binaryDegree f) 2 V ρ)
      (1/((genus f:ℝ)+1)) := by
  let _ : Finite (RGroup f (2*(genus f+1))) := D.finite v
  let L := D.family v
  have hn : f.natDegree ≤ 2*(genus f+1) := (RadicalBound.binaryDegree_bounds D.degree).1
  have hk : 3 ≤ genus f+1 := by unfold genus; have := D.degree; omega
  have hc := rational_collision hn (RadicalBound.binaryDegree_bounds D.degree).2.1 hk
    (reduced_rational D.reduced) L.growth L.radial L.pointwise
    D.Y (empty_boundary D.cover v) D.curves
  obtain ⟨B,-,haff⟩ := infinity_finite f (2*(genus f+1))
  have h := distinct_transfer (L := L) (G := RGroup f (2*(genus f+1))) (rationalFamily f (genus f+1) hn) (by norm_num : (0:ℝ) < 2)
    (RationalSol f) affine B haff (rational_iff f hn) hc J
  have he : ((2:ℕ):ℝ)/(RadicalBound.binaryDegree f:ℝ) = 1/((genus f:ℝ)+1) := by
    change ((2:ℕ):ℝ) / ((2*(genus f+1):ℕ):ℝ) = _
    push_cast
    field_simp
  rw [he] at h
  exact h

end RationalData

theorem rational_twists (v : TruncatedHeightInequality) (D : RationalData f)
    (J : FullInput (D.family v) 2 V) :
    0 < coefficient (RGroup f (RadicalBound.binaryDegree f)) 2
      (RadicalBound.binaryDegree f) 2 V J.rho ∧
    MainTerm (count (RationalSol f) (fun _ ↦ True))
      (coefficient (RGroup f (RadicalBound.binaryDegree f)) 2 (RadicalBound.binaryDegree f)
        2 V J.rho) (1/((genus f:ℝ)+1)) := by
  let _ : Finite (RGroup f (RadicalBound.binaryDegree f)) := D.finite v
  refine ⟨J.positive (RGroup f (RadicalBound.binaryDegree f)) (by norm_num),?_⟩
  rw [← accept_all]
  exact D.asymptotic v (a := .all) (ρ := J.rho) J.estimates

end BeyondBox.GranvilleTwists
