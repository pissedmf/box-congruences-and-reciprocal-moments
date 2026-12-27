module

public import BeyondBox.SpecializationFields.Specialization
public import BeyondBox.SpecializationFields.Action
public import BeyondBox.SpecializationFields.Realization
public import BeyondBox.SpecializationFields.Product
public import BeyondBox.FieldParameters.Presentation
public import BeyondBox.FieldParameters.Family

/-!
# Specialization fields with the full product of local integrals
-/

@[expose] public section

noncomputable section

open Finset Filter Real MeasureTheory BoxMoments.Geometry BeyondBox.BranchFactors BeyondBox.FieldParameters
open scoped Classical

namespace BeyondBox.SpecializationFields

namespace FixedCover

open BeyondBox.FieldParameters.Canonical

variable {τ ι κ X : Type*} [Fintype ι] {A : Reduced τ} {pairs : Datum → Prop}
    {m B b : ℕ} {Z : Cover A ι m B} {hv : Truncated pairs} {M : Models pairs A}
    {f : τ → κ} {d : κ → ℕ}

def counted (Z : Cover A ι m B) (hv : Truncated pairs) (M : Models pairs A)
    (connected : κ → Prop) (hd : ∀ t, d (f t) = Z.disc t) : Counted f d B where
  connected := connected
  params := fun T => (discBall Z hv M (T ^ B)).filter (connected ∘ f)
  mem := by
    intro T _ t
    simp [discBall,hd,and_comm]

variable {Y : Nat.Primes → Type*} [∀ p, MeasurableSpace (Y p)]
    {μ : ∀ p, Measure (Y p)} [∀ p, IsFiniteMeasure (μ p)]
    {hb : 0 < b} {hz : Z.bad ∣ b} {G : Region (2 * (m : ℝ) / B)}
    {connected : κ → Prop} {hd : ∀ t, d (f t) = Z.disc t}

/-- The only integral-point tests in I are a translated lattice bound and
single-prime readings. Finite discriminant balls are built from the height bound. -/
def canonicalData (U : Family X μ m B b) (hg : U.loss hb ≤ G.C)
    (I : Inputs Z hv M hb hz G U.depths)
    (V : Fibres (model Z hv M hb hz) m (connected ∘ f))
    (hd : ∀ t, d (f t) = Z.disc t) :
    BeyondBox.SpecializationFields.SieveData Z (counted Z hv M connected hd) (model Z hv M hb hz) U.rows G where
  label := hd
  degree := rfl
  height := fun _ => rfl
  disc := fun _ => rfl
  excess := fun _ => rfl
  bounds := U.bounds hb G hg
  depth := U.depths
  refinement := U.refinement
  ordinary := U.ordinary hb
  charts := I.sieveData.charts.congruences
  fibres := V

variable {Γ K : Type*} [Group Γ] [Fintype Γ] [MulAction Γ τ] [Field K] [CharZero K]
    {F : SplitForm K A.r} {A₀ : PrimitiveChart F A.h A.F}

/-- The numerator is a finite set of isomorphism classes of actual subfields of
the chosen algebraic closure of the rationals. No input on tuple multiplicity
or any precomputed field count is used for this main term. -/
theorem field_theorem (U : Family X μ m B b) (hg : U.loss hb ≤ G.C)
    (I : Inputs Z hv M hb hz G U.depths)
    (V : Fibres (model Z hv M hb hz) m (connected ∘ f))
    (L : BeyondBox.SpecializationFields.Realization (counted Z hv M connected hd))
    (H : HeathBrown F F) (E : RationalSchemes A₀ A₀ f f (sameOrbit Γ))
    (symm : Symmetry Γ f) :
    let c := G.V / (2 * (Fintype.card Γ : ℝ)) *
      ∏' p, ∫ y, localWeight B p ((U.place p).v y) ((U.place p).d y) ∂μ p
    0 < c ∧ Expansion (fun X => (L.specializations X).card) c
      (2 / B) ((2 - saving m B) / B) := by
  obtain ⟨_,h₀,h₁⟩ := cover_parameters Z
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) Z.branch.hyperbolic
  have hr : 3 ≤ A.r := by rw [Z.degree]; exact Z.branch.three_le
  have D := canonicalData U hg I V hd
  obtain ⟨hc,hs⟩ := distinct_specialization_fields D hv M H (E.toIsom hr) symm
  have ht := L.expansion (a := 2 / B) (e := (2 - saving m B) / B)
    (c := G.V / (2 * (Fintype.card Γ : ℝ)) * U.rows.eulerI) hB hs
  have he := euler_integral μ B (fun p => (U.place p).v) (fun p => (U.place p).d)
    U.realization U.depths (U.bounds hb G hg) h₀ h₁
  rw [he] at hc ht
  exact ⟨hc,ht⟩

theorem moment_theorem (U : Family X μ m B b) (hg : U.loss hb ≤ G.C)
    (I : Inputs Z hv M hb hz G U.depths)
    (V : Fibres (model Z hv M hb hz) m (connected ∘ f))
    (hd : ∀ t, d (f t) = Z.disc t)
    (H : HeathBrown F F) (E : RationalSchemes A₀ A₀ f f (sameOrbit Γ))
    (symm : Symmetry Γ f) (P : ∀ s, PowerModel pairs A Z.bad.primeFactors s) :
    Conclusions Γ (counted Z hv M connected hd).points f G.V
      (∏' p, ∫ y, localWeight B p ((U.place p).v y) ((U.place p).d y) ∂μ p)
      (2 / B) ((2 - saving m B) / B) := by
  obtain ⟨_,h₀,h₁⟩ := cover_parameters Z
  have hr : 3 ≤ A.r := by rw [Z.degree]; exact Z.branch.three_le
  have D := canonicalData U hg I V hd
  have h := specialization_moments D hv M H (E.toIsom hr) symm P
  rw [euler_integral μ B (fun p => (U.place p).v) (fun p => (U.place p).d)
    U.realization U.depths (U.bounds hb G hg) h₀ h₁] at h
  exact h

end FixedCover

end BeyondBox.SpecializationFields
