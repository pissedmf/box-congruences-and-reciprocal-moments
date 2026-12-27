module

public import BeyondBox.SquareSieve.Supply
public import BeyondBox.SquareAlgebra.Multiplicity
public import BoxMoments.Vojta.Specialization

/-!
# Specializing the rational-point inequality on the repetition charts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open BoxMoments.Geometry SquareAlgebra MvPolynomial

/-- Rational-point version of the truncated inequality on the fixed
pairs with presentations from the existing BoxMoments library. -/
def RationalTruncation : Prop :=
  ∀ Y : FixedPair, BoxMoments.Vojta.compatible Y → Y.inequality

theorem rational_of_upstream (v : OAI.NumberTheory.Vojta.TruncatedHeightInequality) :
    RationalTruncation := BoxMoments.Vojta.fixed_pairs v

variable {s : ℕ} {ok : ℝ → SquareSieve.Triple → Prop}
    {I : Ideal (Equations s)} {m : Chart ok I}

/-- A chart in the repetition proof, realized on one fixed resolution.
The chart need only record the inverse rational map and bounded
discrepancies on a dense open. -/
structure Resolved (m : Chart ok I) where
  Y : FixedPair
  presentation : BoxMoments.Vojta.Presentation Y
  K : ℝ
  A : ℝ
  B : ℝ
  chart : ∀ Z : Set Y.X, IsClosed Z → Z ≠ Set.univ → ∃ Q ∉ I,
    ∀ t : Tuple s, I ≤ RingHom.ker (eval t) → eval t Q ≠ 0 →
      ∃ y : InteriorPoint Y.π Y.D, Y.point y ∉ Z ∧
        m.canonical t ≤ Y.hKD y + K ∧ Y.hA y ≤ m.ample t + A ∧
        Y.count y ≤ m.counting t + B

theorem Resolved.truncated (v : RationalTruncation) (r : Resolved m) :
    SquareAlgebra.Truncated m := by
  intro N hN
  have hq : 0 < (N : ℚ)⁻¹ := by positivity
  obtain ⟨Z,hZ,hZ',C,hC⟩ := v r.Y ⟨r.presentation⟩ _ hq
  obtain ⟨Q,hQ,lift⟩ := r.chart Z hZ hZ'
  refine ⟨Q,hQ,C + r.K + r.B + (N : ℝ)⁻¹ * r.A,?_⟩
  intro t hI ht
  obtain ⟨y,hy,hk,ha,hb⟩ := lift t hI ht
  have hv := hC y hy
  push_cast at hv
  linarith only [hv, hk, hb, mul_le_mul_of_nonneg_left ha
    (show 0 ≤ (N : ℝ)⁻¹ by positivity)]

/-- The exceptional alternative for a component with non-dense rational
points, or a geometric presentation of the component. -/
def Resolutions (ok : ℝ → SquareSieve.Triple → Prop) (κ : ℝ) : Prop :=
  ∀ s : ℕ, 0 < s → 10 < (2 - κ) * s → ∀ I : Ideal (Equations s), I.IsPrime →
    (∀ i, branchAt i ∉ I) →
    (∃ Q ∉ I, ∀ t : Tuple s, I ≤ RingHom.ker (eval t) → eval t Q = 0) ∨
    ∃ m : Chart ok I, Nonempty (Resolved m)

theorem Resolutions.models (v : RationalTruncation) {κ : ℝ}
    (g : Resolutions ok κ) (C : ℝ) : Models ok κ C := by
  intro s hs hk I hI hi
  rcases g s hs hk I hI hi with h | ⟨m,⟨r⟩⟩
  · exact .inl h
  · exact .inr ⟨m,r.truncated v⟩

theorem repetitions_of_resolutions (v : RationalTruncation) {κ : ℝ} {P a : ℕ}
    (hk : κ < 2) (g : Resolutions (suitable P a κ) κ) : Repetitions P a κ := by
  refine uniform_repetitions hk (by norm_num : (0 : ℝ) < 8) ?_ ?_ ?_ (g.models v 8)
  · rintro _ _ ⟨q,h⟩
    exact h.d_pos
  · rintro _ _ ⟨q,h⟩
    exact h.clean.primitive
  · rintro _ _ ⟨q,h⟩
    exact ⟨h.positive,h.branch_hi⟩

end BeyondBox.SquareSieve
