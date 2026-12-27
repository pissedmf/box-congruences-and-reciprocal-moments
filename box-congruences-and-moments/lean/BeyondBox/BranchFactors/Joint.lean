module

public import BeyondBox.BranchFactors.Valuation

/-!
# A single precision for local fibre labels and all branch valuations
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [Fact p.Prime] {τ V ι σ : Type*} [Fintype ι]

/-- Evaluate a binary form (or any integral form) at a local section. -/
def value (F : ι → MvPolynomial σ ℤ) (X : τ → σ → ℤ_[p]) (x : τ) (i : ι) :=
  (F i).eval₂ (Int.castRingHom _) (X x)

theorem joint_precision (A : Charts p τ V) (F : ι → MvPolynomial σ ℤ)
    (X : τ → σ → ℤ_[p]) (hn : ∀ x, ∏ i, value F X x i ≠ 0)
    (hk : ∀ x, A.depth x = (∏ i, value F X x i).valuation)
    (hd : ∀ x y k, (∀ j, (p:ℤ_[p])^k ∣ X y j - X x j) → A.distance x y ≤ radius p k) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ x y,
      (∀ j, (p:ℤ_[p])^(A.depth x + c) ∣ X y j - X x j) →
      A.label x = A.label y ∧ ∀ i,
        (value F X y i).valuation = (value F X x i).valuation := by
  obtain ⟨c,hc,h⟩ := A.precision
  refine ⟨c,hc,?_⟩
  intro x y he
  have hlt : (∏ i, value F X x i).valuation < A.depth x + c := by rw [← hk x]; omega
  have hh := branch_precision F (x := X x) (y := X y) (hn x) hlt he
  exact ⟨h _ _ (hd _ _ _ he),fun i => (hh i).2⟩

end BeyondBox.BranchFactors
