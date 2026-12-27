module

public import BeyondBox.GranvilleTwists.Modular
public import BeyondBox.GranvilleTwists.Explicit
public import BeyondBox.GranvilleTwists.HaarPlaces
public import BeyondBox.GranvilleCount.Inputs

/-!
# Granville's two counts with the local Haar products
-/

@[expose] public section

noncomputable section

open Polynomial MeasureTheory BeyondBox.GranvilleCount OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {f : ℤ[X]}

def integralProb (f : ℤ[X]) (p : Nat.Primes) (h : ℕ) : ℝ :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  normalizedHaar (PadicReduction.lineEvent p.val f h)

def rationalProb (f : ℤ[X]) (n : ℕ) (p : Nat.Primes) (h : ℕ) : ℝ :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  normalizedHaar (PadicReduction.planeEvent p.val f n h)

def c₁ (f : ℤ[X]) :=
  explicitCoefficient (IGroup f) 1 f.natDegree 1 (leadingVolume (realPoly f)) (integralProb f)

def c₂ (f : ℤ[X]) :=
  explicitCoefficient (RGroup f (RadicalBound.binaryDegree f)) 2 (RadicalBound.binaryDegree f)
    2 (volume.real (body (realForm f (RadicalBound.binaryDegree f))))
    (rationalProb f (RadicalBound.binaryDegree f))

theorem granville_integral (v : TruncatedHeightInequality) (D : IntegralData f)
    (hb : LineBW f) :
    0 < c₁ f ∧ MainTerm (count (IntegralSol f) (fun _ ↦ True)) (c₁ f) (1/(f.natDegree:ℝ)) := by
  let J := lineFull (f := f) (D.family v) rfl rfl D.reduced hb
  have h : ∀ p : Nat.Primes, ∀ t, J.localProb p t = integralProb f p t := by
    intro p t
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact PadicReduction.lineA_haar f p.val t
  rw [c₁,← J.explicit (IGroup f) h]
  exact integral_twists v D J

def RationalData.sieve (D : RationalData f) (v : TruncatedHeightInequality)
    (hb : PlaneBW f (RadicalBound.binaryDegree f)) :=
  let hd := RadicalBound.binaryDegree_bounds D.degree
  planeSplit (f := f) (D.family v) rfl rfl hd.1 hd.2.1
    ⟨genus f+1,by change 2*(genus f+1) = _; rw [two_mul]⟩ D.reduced hb

theorem granville_rational (v : TruncatedHeightInequality) (D : RationalData f)
    (hb : PlaneBW f (RadicalBound.binaryDegree f)) :
    0 < c₂ f ∧ MainTerm (count (RationalSol f) (fun _ ↦ True)) (c₂ f)
      (1/((genus f:ℝ)+1)) := by
  let J := (D.sieve v hb).all
  have h : ∀ p : Nat.Primes, ∀ t, J.localProb p t =
      rationalProb f (RadicalBound.binaryDegree f) p t := by
    intro p t
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact PadicReduction.planeA_haar f (RadicalBound.binaryDegree f) p.val t
  unfold c₂
  rw [← J.explicit (RGroup f (RadicalBound.binaryDegree f)) h]
  exact rational_twists v D J

theorem granville_fields (v : TruncatedHeightInequality) {C : CurvePoints}
    {P : PicardData C.Pair} (S : SymmetricData P C.label)
    {i : P.Pencil} (M : PencilModel P C.label i f) (hg : genus f = P.genus)
    (D : RationalData f) (hb : PlaneBW f (RadicalBound.binaryDegree f)) :
    ∃ c : ℝ, 0 < c ∧ MainTerm (fields C.New) c (1/((P.genus:ℝ)+1)) :=
  ⟨_,CurvePoints.new_with_pencil v S M hg D (D.sieve v hb)⟩

end BeyondBox.GranvilleTwists
