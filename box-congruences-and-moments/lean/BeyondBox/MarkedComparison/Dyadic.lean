module

public import BeyondBox.MarkedComparison.Hughes

/-!
# Summing the shifted dyadic Hughes estimates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {ι τ : Type*} [Fintype ι]

def dyadic (s : ℤ) (x : ℝ) (n : ℕ) : Prop :=
  x < (n:ℝ) + s ∧ (n:ℝ) + s ≤ 2*x

def windowGap (s : ℤ) (x : ℝ) (D : ℕ → ℝ) (h : ℕ) (p : ι → ℕ) : ℝ :=
  let n := (∏ i, p i) * h
  if dyadic s x n then D n else 0

theorem Hughes.dyadic_sum {H : Finset ℕ} {A : Finset (ι → ℕ)}
    {D : ℕ → ℝ} {s : ℤ} {U : Finset τ} {x E : τ → ℝ}
    (h : ∀ u ∈ U, Hughes H A (windowGap s (x u) D) (E u))
    (hpart : ∀ h ∈ H, ∀ p ∈ A,
      D ((∏ i, p i)*h) ≠ 0 → ∃! u, u ∈ U ∧ dyadic s (x u) ((∏ i, p i)*h)) :
    Hughes H A (fun h p => D ((∏ i, p i)*h)) (∑ u ∈ U, E u) := by
  intro ξ hξ
  calc
    _ ≤ ∑ h ∈ H, ∑ u ∈ U, ‖twist A (windowGap s (x u) D h) ξ‖ := by
      refine sum_le_sum fun i hi => ?_
      refine (le_of_eq (congrArg norm ?_)).trans (norm_sum_le _ _)
      unfold twist
      rw [sum_comm (s := U)]
      refine sum_congr rfl fun p hp => ?_
      by_cases hd : D ((∏ k, p k)*i) = 0
      · simp [windowGap, hd]
      obtain ⟨u, ⟨hu, hw⟩, hu'⟩ := hpart i hi p hp hd
      rw [sum_eq_single_of_mem u hu]
      · simp [windowGap, hw]
      · intro v hv hne
        have hh : ¬dyadic s (x v) ((∏ k, p k)*i) := fun e => hne (hu' v ⟨hv,e⟩)
        simp [windowGap, hh]
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun u hu => h u hu ξ hξ

end BeyondBox.MarkedComparison
