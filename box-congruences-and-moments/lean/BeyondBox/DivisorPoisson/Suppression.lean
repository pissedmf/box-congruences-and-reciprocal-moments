module

public import BeyondBox.DivisorPoisson.Pressure
public import BeyondBox.DivisorPoisson.Pattern
public import BeyondBox.DivisorPoisson.Scale
public import BeyondBox.DigitMatrix.Profile

/-!
# Conditional suppression at a fixed frequency profile
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open MeasureTheory Real DivisorProfile RandomOscillation Module
open scoped NNReal

namespace Rates

variable {r k J : ℕ} {b C : ℝ} (p : Rates r b C)

def cutoff (j : Fin J) := exp (p.A * j.val)

def Twisted (P : Blocks (p.depth k)) (X : ℝ) : Prop :=
  ∀ j ∈ p.active (p.depth k), ∀ ξ : Fin p.m → ℝ, (∀ i, ξ i ∈ bandSet k) →
    ∀ v : Fin p.m → Fin (r+1), p.cutoff j < |column r v ⬝ᵥ ξ| →
      ‖∑ q, (rate (P j) q:ℂ) *
        phase (-(column r v ⬝ᵥ ξ) * (log q.val / log X))‖ ≤
          harmonic (P j) * p.tolerance

def codim (H : Submodule ℝ (Fin p.m → ℝ)) := p.m - finrank ℝ H

def profile (ξ : Fin p.m → ℝ) : Fin J → Submodule ℝ (Fin p.m → ℝ) :=
  DigitMatrix.profile (columns p.m r) p.A ξ

def slot (s : Finset ℕ) (X : ℝ) (ξ : Fin p.m → ℝ) (q : ↥s) :=
  ∏ i, letter r (log q.val / log X) (ξ i)

theorem norm_slot (s : Finset ℕ) (X : ℝ) (ξ : Fin p.m → ℝ) (q : ↥s) :
    ‖p.slot s X ξ q‖ ≤ 1 :=
  norm_prod_le_one (fun _ => (shift_letter _ _).bounded _)

theorem enough_slot {P : Blocks (p.depth k)} {X : ℝ} (h : p.Twisted P X)
    {j : Fin (p.depth k)} (hj : j ∈ p.active (p.depth k))
    (ξ : Fin p.m → ℝ) (hξ : ∀ i, ξ i ∈ bandSet k) :
    ‖∫ v in enough p.d, ∏ q, p.slot (P j) X ξ q ^ v q ∂counts (rate (P j))‖ ≤
      p.decay (p.codim (p.profile ξ j)) ^ p.d := by
  refine norm_enough (rate (P j)) (p.slot (P j) X ξ) p.d (p.norm_slot _ X ξ)
    (exp_pos _).le (p.decay_le (p.codim (p.profile ξ j))) ?_
  refine p.letter_average (rate (P j)) (fun q => log q.val / log X) ξ
    (p.cutoff j) (p.profile ξ j) ?_ ?_ ?_
  · intro v hv
    exact Submodule.subset_span
      ⟨mem_image.mpr ⟨v,mem_univ _,rfl⟩,(mem_filter.mp hv).2⟩
  · exact fun i => (p.threshold_small j).trans (hξ i).1
  · rw [rate_total]
    exact h j hj ξ hξ

theorem pattern_G {P : Blocks (p.depth k)} {X : ℝ} (h : p.Twisted P X)
    (s : Finset (Fin (p.depth k))) (ξ : Fin p.m → ℝ) (hξ : ∀ i, ξ i ∈ bandSet k) :
    G ((independent P).restrict (p.pattern P s)) (modelFT P r X) ξ ≤
      ∏ j ∈ p.active (p.depth k) \ s, p.decay (p.codim (p.profile ξ j)) ^ p.d := by
  let F (j : Fin (p.depth k)) (v : BlockSpace (P j)) :=
    ∏ q, p.slot (P j) X ξ q ^ v q
  have hi (j : Fin (p.depth k)) :
      ‖∫ v in p.cell P s j, F j v ∂counts (rate (P j))‖ ≤
        if j ∈ p.active (p.depth k) \ s then
          p.decay (p.codim (p.profile ξ j)) ^ p.d else 1 := by
    split
    · rename_i hj
      obtain ⟨hj', hs⟩ := mem_sdiff.mp hj
      rw [cell, ite_eq_right hs, ite_eq_left hj']
      exact p.enough_slot h hj' ξ hξ
    · refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (C := 1) ?_).trans ?_
      · intro v _
        exact norm_prod_le_one (fun q => by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (p.norm_slot _ X ξ q))
      · rw [one_mul]
        exact measureReal_le_one
  rw [G, independent, pattern, Measure.restrict_pi_pi]
  simp_rw [model_columns]
  change ‖∫ v, ∏ j, F j (v j) ∂Measure.pi (fun j => (counts (rate (P j))).restrict
    (p.cell P s j))‖ ≤ _
  rw [integral_fintype_prod_eq_prod F, norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hi j)).trans ?_
  rw [← prod_filter, filter_mem_eq_inter, univ_inter]

end Rates

end BeyondBox.DivisorPoisson
