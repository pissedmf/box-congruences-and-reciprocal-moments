module

public import BeyondBox.SymmetricCover.Lifts
public import BeyondBox.SymmetricCover.PrimeProduct
public import BeyondBox.SymmetricCover.RealEvaluation
public import BeyondBox.SpecializationFields.Counted

/-!
# The explicit sextic specialization count and the exceptional field bound
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory BoxMoments.Geometry BeyondBox.BranchFactors BeyondBox.SpecializationFields
open scoped Classical

namespace BeyondBox.SymmetricCover

def cStar := coefficient (∫ t : ℝ, integrand t) (∏' p, localFactor p)

theorem cStar_eq : cStar = coefficient realValue (∏' p, localFactor p) := by
  rw [cStar, real_formula.2.1]

theorem cStar_pos : 0 < cStar := by
  rw [cStar_eq, coefficient]
  exact div_pos (mul_pos area_euler.2 explicit_euler.2.2) (by norm_num)

variable {Γ τ κ K : Type*} [Group Γ] [Fintype Γ] [MulAction Γ τ]
    [Field K] [CharZero K] {f : τ → κ} {d : κ → ℕ}
    {N : Counted f d 14} {A : Reduced τ} {F : SplitForm K A.r}
    {A₀ : PrimitiveChart F A.h A.F} {neg : τ → τ} {pairs : Datum → Prop}
    {bad : Finset ℕ} {S : ℝ → Finset τ}

/-- The input estimate counts connected parameters before quotienting by signs.
The exceptional estimate concerns the entire parameter set over each field. -/
theorem sextic_specializations
    (Q : Contacts A (d ∘ f) bad explicitData) (hbad : 0 < supportProduct bad)
    (hb : HeathBrown F F) (E : IsomSchemes A₀ A₀ f f (sameOrbit Γ))
    (H : LiftAction Γ τ neg) (hf : ∀ x, f (neg x) = f x)
    (P : ParameterEstimates N A S (volume region).toReal (∏' p, localFactor p) (saving 6 14))
    (hv : Truncated pairs) (models : ∀ s, PowerModel pairs A bad s) :
    Estimate (fun X => (N.fields X).card) cStar (1 / 7) (1 / 196000) ∧
      Upper (fun X => (extraFields (N.points X) neg f).card) (1 / 7 - 1 / 196000) := by
  have h := fields_and_moments Q hbad hb E (H.symmetry hf) P hv models
  rw [real_formula.2.2] at h
  rw [cStar_eq]
  apply sextic_field_asymptotic _ H.size neg H.orbit
  simpa only [saving, Nat.cast_ofNat] using h

end BeyondBox.SymmetricCover
