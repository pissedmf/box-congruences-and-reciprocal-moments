module

public import BeyondBox.FieldParameters.Conclusion
public import BeyondBox.FieldParameters.Coordinates

/-!
# Connected parameters and the positive product of actual local volumes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open BranchFactors BoxMoments.Geometry MeasureTheory Filter

namespace Canonical
variable {τ ι : Type*} [Fintype ι] {R : Reduced τ} {m B b : ℕ}
    {Y : Nat.Primes → Type*} [∀ p, MeasurableSpace (Y p)] {μ : ∀ p, Measure (Y p)}
    [∀ p, IsFiniteMeasure (μ p)] {C : ℝ} {pairs : Datum → Prop}
    {connected : τ → Prop}

/-- Parameter asymptotic with the unrestricted semialgebraic lattice
theorem and actual homogeneous branch volume. -/
theorem branch_parameters (Z : Cover R ι m B) (hv : Truncated pairs) (M : Models pairs R)
    (hb : 0 < b) (hz : Z.bad ∣ b) (ha : Adequate b)
    (f : ℝ × ℝ → ℝ) (hh : Homogeneous f B) (hcont : Continuous f) (hn : ∃ z, f z ≠ 0)
    (hl : OrderBound (fun t ↦ f (1,t)) Z.branch.maxIndex)
    (hr : OrderBound (fun t ↦ f (t,1)) Z.branch.maxIndex)
    (J : Coordinates τ) (W : Identification Z J f)
    (A : ∀ p, Residue (μ p) p m b C) (hc : 0 ≤ C) (S : Specialization Z J A)
    (arch : Volume.BarroeroWidmer f)
    (V : Fibres (model Z hv M hb hz) m connected) :
    let c₀ := volume.real (region f) / 2 *
      ∏' p, ∫ y, localWeight B p ((A p).v y) ((A p).d y) ∂μ p
    0 < c₀ ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ X : ℝ in atTop,
      |(count Z hv M connected X : ℝ) - c₀ * X ^ (2 / (B : ℝ))| ≤
        c * X ^ ((2 - (1 - 2 * (m:ℝ) / B) / 2000) / B) := by
  obtain ⟨G, hg, hcap⟩ := Volume.has_region hh hcont hn hl hr
  have h := parameter_integral Z hv M hb hz ha G J A hc S
    (W.unrestricted hv M hb hz hh hcap arch) V
  rw [hg] at h
  exact h

end Canonical

end BeyondBox.FieldParameters
