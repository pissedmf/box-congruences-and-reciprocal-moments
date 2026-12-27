module

public import BeyondBox.GranvilleTwists.Endpoints
public import BeyondBox.GranvilleTwists.Pencil

/-!
# Main term for quadratic fields with a new point
-/

@[expose] public section

noncomputable section

open Polynomial BeyondBox.GranvilleCount OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {A : Type*} {P : PicardData A} {D : A → ℤ} {f : ℤ[X]} {V : ℝ}

def rationalCoefficient (f : ℤ[X]) (V : ℝ) (ρ : ℕ → ℕ → ℝ) : ℝ :=
  coefficient (RGroup f (RadicalBound.binaryDegree f)) 2
    (RadicalBound.binaryDegree f) 2 V ρ

def fieldCoefficient (f : ℤ[X]) (V : ℝ) (ρ τ : ℕ → ℕ → ℝ) : ℝ :=
  rationalCoefficient f V ρ + (4:ℝ)^(-(1/((genus f:ℝ)+1))) * rationalCoefficient f V τ

/-- The degree-two-pencil case. All inputs refer to the same external
height inequality. The disjoint restricted argument counts are used
before ordering by absolute discriminant. -/
theorem quadratic_fields (v : TruncatedHeightInequality) (S : SymmetricData P D)
    {i : P.Pencil} (M : PencilModel P D i f) (hg : genus f = P.genus)
    (R : RationalData f) (J : SplitInput (R.family v) 2 V) :
    0 < fieldCoefficient f V J.first J.second ∧
    MainTerm (fields (Set.range D)) (fieldCoefficient f V J.first J.second)
      (1/((P.genus:ℝ)+1)) := by
  let _ : Finite (RGroup f (RadicalBound.binaryDegree f)) := R.finite v
  obtain ⟨h₁,h₂,hs⟩ := J.signs (RGroup f (RadicalBound.binaryDegree f)) (by norm_num)
  have hpos := J.all.positive (RGroup f (RadicalBound.binaryDegree f)) (by norm_num)
  refine ⟨coefficient_positive h₁ h₂ (hs ▸ hpos) _,?_⟩
  rw [← hg]
  have hu := R.asymptotic v (a := .one) (ρ := J.first) J.one
  have hv := R.asymptotic v (a := .other) (ρ := J.second) J.other
  rw [show Part.accept .one = (fun e ↦ e ≡ 1 [ZMOD 4]) by funext e; rfl] at hu
  rw [show Part.accept .other = (fun e ↦ ¬ e ≡ 1 [ZMOD 4]) by funext e; rfl] at hv
  exact pencil_fields S v M (by positivity : 0 < 1/((genus f:ℝ)+1)) hu hv

/-- Omitting the finitely many labels contributed only by exceptional
points preserves the coefficient and a power saving. -/
theorem after_deletion (D : A → ℤ) {U : Set ℤ} {E : Set A} (hE : E.Finite)
    (hU : ∀ d, d ∈ U ↔ ∃ x ∉ E, D x = d) {c a : ℝ} (ha : 0 < a)
    (h : MainTerm (fields (Set.range D)) c a) : MainTerm (fields U) c a := by
  refine fields_transfer h ha (CountBound.finite (hE.image D)) ?_ ?_
  · intro d hd
    obtain ⟨x,-,hx⟩ := (hU d).mp hd
    exact Or.inl ⟨x,hx⟩
  · rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ E
    · exact Or.inr ⟨x,hx,rfl⟩
    · exact Or.inl ((hU _).mpr ⟨x,hx,rfl⟩)

end BeyondBox.GranvilleTwists
