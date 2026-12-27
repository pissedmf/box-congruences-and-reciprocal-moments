module

public import BeyondBox.ModularMoment.Models
public import BeyondBox.MomentGeometry.Large

/-!
# Weighted Theorem A from the arithmetic and geometric models
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.MomentGeometry
open scoped Classical

namespace BeyondBox.ModularMoment

open scoped Pointwise

variable {t : ℕ} {k : Fin t → ℕ} {ε C₀ : ℝ} {pairs : Datum → Prop}

theorem from_models (he : 0 < ε) (hk : ∀ j, 0 < k j) (ht : 0 < t)
    (geom : GenericInput k) (V : Truncated pairs)
    (small : SmallModels pairs k C₀) (large : LargeInput pairs k C₀) :
    ∃ L : ℝ, 1 ≤ L ∧ Estimate k (fun _ _ => True) ε C₀ L :=
  weighted he (show Packing k (fun _ _ => True) ε C₀ from counts k _ he geom
    (model_regular he hk ht V small large))

/-- The weighted estimate at the sum of the degrees, with all
individual equation losses visible. -/
theorem theorem_A (he : 0 < ε) (hk : ∀ j, 0 < k j) (ht : 0 < t)
    (geom : GenericInput k) (V : Truncated pairs)
    (small : SmallModels pairs k C₀) (large : LargeInput pairs k C₀) :
    let K := ∑ j, k j
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
      A.Nonempty → ((A+A).card:ℝ) ≤ C₀ * A.card → ∀ w : A → ℂ,
      moment k (fun x : A => (x:ZMod p)) w K ≤
        L * (A.card:ℝ)^ε * (∏ j, max 1 ((A.card:ℝ)^k j / p)) *
          twoNorm univ w ^ (2*K) := by
  intro K
  obtain ⟨L,hL,H⟩ := from_models he hk ht geom V small large
  refine ⟨L,hL,?_⟩
  intro p _ A ha hd w
  rw [pow_mul,twoNorm_sq]
  simpa only [K,Nat.sub_self,pow_zero,mul_one,loss] using H p A ha hd trivial w K

theorem sharp_from_models (he : 0 < ε) (hk : ∀ j, 0 < k j) (ht : 0 < t)
    (geom : GenericInput k) (V : Truncated pairs)
    (small : SmallModels pairs k 2) (large : LargeInput pairs k 2) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (p : ℕ) [Fact p.Prime] (N : ℕ), 0 < N → N ≤ p →
      ∀ s : ℕ, ∑ j, k j ≤ s →
        let M := moment k (interval p N) (fun _ => 1) s
        (N:ℝ)^(2*s - ∑ j, k j) * loss k N p ≤ (s+1:ℝ)^t * M ∧
        M ≤ L * (N:ℝ)^ε * loss k N p * (N:ℝ)^(2*s - ∑ j, k j) :=
  sharp k he geom (model_regular he hk ht V small large)

theorem cubic_from_models (he : 0 < ε) (V : Truncated pairs)
    (g₂ : GenericInput quadratic) (g₃ : GenericInput cubic)
    (s₂ : SmallModels pairs quadratic C₀) (s₃ : SmallModels pairs cubic C₀)
    (b₂ : LargeInput pairs quadratic C₀) (b₃ : LargeInput pairs cubic C₀) :
    ∃ L₂ L₃ : ℝ, 1 ≤ L₂ ∧ 1 ≤ L₃ ∧
      ∀ (p : ℕ) [Fact p.Prime] (C : ℝ), 1 ≤ C → ∀ A : Finset (ZMod p),
        A.Nonempty → ((A+A).card:ℝ) ≤ C₀*A.card → (A.card:ℝ)^2 ≤ C*p → ∀ w : A → ℂ,
          let a := fun x : A => (x:ZMod p)
          moment cubic a w 6 ≤ L₃ * C^3 * √C * (p:ℝ)^((1:ℝ)/2+ε) *
            twoNorm univ w ^ 12 ∧
          moment cubic a w 5 ≤ (L₂ * L₃^2 * C^8)^((1:ℝ)/3) *
            (A.card:ℝ)^(ε + 2/3) * mass univ w ^ 5 := by
  obtain ⟨L₂,h₂,H₂⟩ := from_models he (k:=quadratic) (by decide) (by decide) g₂ V s₂ b₂
  obtain ⟨L₃,h₃,H₃⟩ := from_models he (k:=cubic) (by decide) (by decide) g₃ V s₃ b₃
  refine ⟨L₂,L₃,h₂,h₃,?_⟩
  intro p _ C hc A ha hd hn w
  exact ⟨cubic_upper H₃ he h₃ hc A ha hd hn w,
    (cubic_example H₂ H₃ h₂ h₃ hc A ha hd hn w).2⟩

end BeyondBox.ModularMoment
