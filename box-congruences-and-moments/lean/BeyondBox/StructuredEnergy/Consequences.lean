module

public import BeyondBox.StructuredEnergy.Bounds

/-!
# Uniform estimates for nonlinear plane curves and surfaces
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

open scoped Polynomial.Bivariate

open BeyondBox.ExpansionReduction

variable (pc : PlaneInput)
  (norm : ∀ p : ℕ, ∀ [Fact p.Prime], PlaneLuroth (Geo p))
  (proj : ∀ p : ℕ, ∀ [Fact p.Prime], SmoothProjection (Geo p))

include pc norm proj

/-- Line 520, plane-curve assertion. -/
theorem plane_under_estimate (d k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p n : ℕ) [Fact p.Prime] (A B : Finset (ZMod p))
      (F : (Geo p)[X][Y]), n^2 ≤ p → Small A k → Small B k → A.card = n → B.card = n →
      Irreducible F → Nonlinear F → BoxDeg F d →
      ((sites p A B F).card : ℝ) ≤ C * (n:ℝ)^(1/2 + ε) := by
  obtain ⟨M,hM,hpc⟩ := area_of_plane pc d k hε
  refine ⟨planeFactor d k M, by unfold planeFactor; positivity, ?_⟩
  intro p n hp A B F hs ha hb hA hB hi hn hd
  have hN := (card_pos.mpr ha.1).trans_eq hA
  have h := plane_at (norm p) (proj p) hpc hM hε hs ha hb hA hB F hi hn hd
  rw [geometric_card, mul_assoc (planeFactor _ _ _), (scale_root (by positivity : 0 < (n:ℝ))).1] at h
  exact h

/-- Line 520, including the arbitrary third set outside the exceptional
family and the removal of the exception for three structured inputs. -/
theorem surface_under_estimate
    (classic : ∀ p : ℕ, ∀ [Fact p.Prime], SurfaceClassics (Geo p))
    (d k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p n : ℕ) [Fact p.Prime] (A B S : Finset (ZMod p))
      (F : Tri (Geo p)), n^2 ≤ p → Small A k → Small B k →
      A.card = n → B.card = n → S.card = n →
      Irreducible F → ¬ TotalLe F 1 → TotalLe F d →
      (¬ Cylinder (surface F) ∨ Small S k) →
      ((rationalTriples A B S F).card : ℝ) ≤ C * (n:ℝ)^(3/2 + ε) := by
  obtain ⟨M,hM,hpc⟩ := area_of_plane pc d k hε
  refine ⟨surfaceFactor d k M + 1, by unfold surfaceFactor planeFactor; positivity, ?_⟩
  intro p n hp A B S F hs ha hb hA hB hS hi hn hd hex
  have hN := (card_pos.mpr ha.1).trans_eq hA
  apply (Nat.cast_le.mpr (rational_le A B S F)).trans
  apply (surface_at (norm p) (proj p) hpc hM hε hs ha hb hA hB hS
    (classic p F d hi hn hd) hex).trans
  rw [← (scale_root (by positivity : 0 < (n:ℝ)) (ε := ε)).2]
  calc
    _ = surfaceFactor d k M * ((n:ℝ) * (n:ℝ)^ε * Real.sqrt n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end BeyondBox.StructuredEnergy
