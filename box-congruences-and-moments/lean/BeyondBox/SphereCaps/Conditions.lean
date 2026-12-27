module

public import BeyondBox.SphereCaps.Contract
public import BeyondBox.SphereBands.Tensor

/-!
# Two intermediate uniform estimates for rational spheres
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BeyondBox.SphereBands
open scoped Classical

namespace BeyondBox.SphereCaps

def locus (Q : Form) (c : Vec ℚ) (u : ℚ) : Set (Vec ℂ) :=
  {x | Q.q (fun i => x i - (c i : ℂ)) = (u : ℂ)}

def SmallCap (Q : Form) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ (C : ℝ) (D : ℕ), 1 ≤ C ∧
    ∀ (b : ℕ) (w : Vec ℤ) (c : Vec ℚ) (u : ℚ) (R : ℝ),
      0 < b → Nat.Coprime b (content w) → (∀ i, (b : ℚ) * c i = (w i : ℚ)) →
      0 < R → (u : ℝ) = R ^ 2 →
      ∀ (z : Vec ℝ) (r : ℝ) (S : Finset (Vec ℤ)), 1 ≤ r →
        C * r ^ (2+ξ) < b * R → RationalSites Q c u z r S →
          HasEquation S (locus Q c u) D

/-- Constants are independent of the coefficients of both equations. -/
def CurveBound : Prop :=
  ∀ D : ℕ, ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 < C ∧
    ∀ (Q : Form) (c : Vec ℚ) (u : ℚ) (r : ℝ) (z : Vec ℝ) (G : Poly ℚ)
      (A : Finset (Vec ℤ)), 0 < u → 0 ≤ r → G.totalDegree ≤ D →
      (∃ x : Vec ℂ, Q.q (fun i => x i - (c i : ℂ)) = (u : ℂ) ∧ aeval x G ≠ 0) →
      (∀ x ∈ A, Q.q (fun i => (x i : ℚ) - c i) = u ∧ (∀ i, |(x i : ℝ) - z i| ≤ r) ∧
        aeval (fun i => (x i : ℚ)) G = 0) →
      (A.card : ℝ) ≤ C * (1+r)^θ

theorem CurveBound.round (h : CurveBound) : ComplexCurveBound := by
  intro D θ hθ
  obtain ⟨C,hC,h⟩ := h D θ hθ
  refine ⟨C,hC,?_⟩
  intro u r z G A hu hr hd hp hx
  exact h Form.round 0 u r z G A hu hr hd (by simpa using hp)
    (by simpa using hx)

end BeyondBox.SphereCaps
