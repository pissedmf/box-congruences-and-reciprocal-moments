module

public import BeyondBox.ModularMoment.Transition
public import BeyondBox.MomentGeometry.Partition

/-!
# Theorem A, sharpness and the characteristic-zero corollary
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.MomentGeometry
open scoped Classical

namespace BeyondBox.ModularMoment

open scoped Pointwise

variable {t : ℕ} {ε C₀ : ℝ}

/-- Weighted modular Theorem A with the constant uniform in the order,
including all smaller orders at the same loss. -/
theorem modular (k : Fin t → ℕ) (he : 0 < ε) (geom : GenericInput k)
    (arith : RegularInput k (fun _ _ => True) ε C₀) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
      A.Nonempty → ((A+A).card:ℝ) ≤ C₀ * A.card → ∀ (w : A → ℂ) (s : ℕ),
      moment k (fun x : A => (x:ZMod p)) w s ≤
        L * (A.card:ℝ)^ε * (∏ j, max 1 ((A.card:ℝ)^k j / p)) *
          (A.card:ℝ)^(s - ∑ j, k j) * twoNorm univ w ^ (2*s) := by
  obtain ⟨L,hL,H⟩ := weighted (k:=k) (admissible:=fun _ _ => True) (C₀:=C₀) he
    (counts k _ he geom arith)
  refine ⟨L,hL,fun p _ A hA hD w s => ?_⟩
  rw [pow_mul, twoNorm_sq]
  exact H p A hA hD trivial w s

/-- The matching lower estimate holds on a list of distinct residues with
doubling at most two. The two-sided estimate includes the case N = p. -/
theorem sharp (k : Fin t → ℕ) (he : 0 < ε) (geom : GenericInput k)
    (arith : RegularInput k (fun _ _ => True) ε 2) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (p : ℕ) [Fact p.Prime] (N : ℕ), 0 < N → N ≤ p →
      ∀ s : ℕ, ∑ j, k j ≤ s →
        let M := moment k (interval p N) (fun _ => 1) s
        (N:ℝ)^(2*s - ∑ j, k j) * loss k N p ≤ (s+1:ℝ)^t * M ∧
        M ≤ L * (N:ℝ)^ε * loss k N p * (N:ℝ)^(2*s - ∑ j, k j) := by
  obtain ⟨L,hL,H⟩ := weighted (k:=k) (admissible:=fun _ _ => True) (C₀:=2) he
    (counts k _ he geom arith)
  exact ⟨L,hL,fun _ _ _ hn hp _ hs => interval_sharp H hn hp _ hs⟩

/-- A single constant for all characteristic-zero domains. Here the
comparison is needed only when every individual degree fits the modulus. -/
theorem characteristic_zero (k : Fin t → ℕ) (he : 0 < ε) (geom : GenericInput k)
    (arith : RegularInput k (short k) ε C₀) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (R : Type*) [CommRing R] [IsDomain R] [CharZero R],
      MappingIncidences R → ∀ A : Finset R, A.Nonempty →
      ((A+A).card:ℝ) ≤ C₀ * A.card → ∀ (w : A → ℂ) (s : ℕ),
      ∃ J : ℝ, matching k (fun x : A => (x:R)) w s = (J:ℂ) ∧ 0 ≤ J ∧
        J ≤ L * (A.card:ℝ)^ε * (A.card:ℝ)^(s - ∑ j, k j) * twoNorm univ w ^ (2*s) := by
  obtain ⟨L,hL,H⟩ := weighted (k:=k) (admissible:=short k) (C₀:=C₀) he
    (counts k _ he geom arith)
  refine ⟨L,hL,?_⟩
  intro R _ _ _ V A ha hd w s
  rw [pow_mul, twoNorm_sq]
  exact exact_bound V H A ha hd w s

end BeyondBox.ModularMoment
