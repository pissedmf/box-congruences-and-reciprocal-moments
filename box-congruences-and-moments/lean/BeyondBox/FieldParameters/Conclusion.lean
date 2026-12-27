module

public import BeyondBox.FieldParameters.Count
public import BeyondBox.FieldParameters.Specialized

/-!
# Parameter asymptotic from the single-prime local data
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open MeasureTheory BranchFactors BoxMoments.Geometry Filter

namespace Canonical
variable {τ ι : Type*} [Fintype ι] {R : Reduced τ} {m B b : ℕ}
    {Y : Nat.Primes → Type*} [∀ p, MeasurableSpace (Y p)] {μ₀ : ∀ p, Measure (Y p)}
    [∀ p, IsFiniteMeasure (μ₀ p)] {C : ℝ} {pairs : Datum → Prop}
    {connected : τ → Prop}

def enlarge {θ : ℝ} (G : Region θ) (c : ℝ) : Region θ :=
  { G with
    C := max G.C c
    Vle := G.Vle.trans (le_max_left _ _)
    cusp := fun y hy ↦ (G.cusp y hy).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by have := zero_lt_one.trans_le hy; positivity)) }

/-- Discriminant asymptotic using only the individual local domains,
unrestricted translated-lattice estimate and the fixed-cover inputs.
The modulus, signed sieve, finite partitions, Euler product and power
saving are constructed in the proof. -/
theorem parameter_integral (Z : Cover R ι m B) (hv : Truncated pairs) (M : Models pairs R)
    (hb : 0 < b) (hz : Z.bad ∣ b) (ha : Adequate b)
    (G : Region (2 * (m : ℝ) / B)) (J : Coordinates τ)
    (A : ∀ p, Residue (μ₀ p) p m b C) (hc : 0 ≤ C) (S : Specialization Z J A)
    (arch : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop,
      (plane Z hv M hb hz J).Unrestricted G (wholeBox R T) T D)
    (V : Fibres (model Z hv M hb hz) m connected) :
    let c₀ := G.V / 2 * ∏' p, ∫ y, localWeight B p ((A p).v y) ((A p).d y) ∂μ₀ p
    0 < c₀ ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ X : ℝ in atTop,
      |(count Z hv M connected X : ℝ) - c₀ * X ^ (2 / (B : ℝ))| ≤
        c * X ^ ((2 - (1 - 2 * (m:ℝ) / B) / 2000) / B) := by
  obtain ⟨D, hD, h⟩ := arch
  let U := Discrete.family A B hc
  let G' := enlarge G (U.loss hb)
  refine parameter_theorem (G := G') U (le_max_right _ _) J
    (register R J A) D hD h ?_ V
  refine Eventually.of_forall fun T k hk d hd _ ↦ ?_
  have hk' : 0 < k := (mem_Icc.mp hk).1
  have hd' : 0 < d := (mem_Icc.mp hd).1
  exact ⟨S.precision T hb ha hk' hd', ⟨Discrete.localChart A (wholeBox R T)
    (coord J.u) (coord J.v) B hc hb ha hk' hd'⟩⟩

end Canonical

end BeyondBox.FieldParameters
