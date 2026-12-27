module

public import BeyondBox.GranvilleTwists.CountingInput
public import BeyondBox.GranvilleTwists.Cutoff
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Explicit coefficients and the argument-to-twist transfer
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {X G : Type*} {n j : ℕ} {L : Family X n j} {a : Part} {e V : ℝ}
  {ρ : ℕ → ℕ → ℝ}

/-- Full real volume, primitive local law and the symmetry divisor. -/
def coefficient (G : Type*) (j n : ℕ) (e V : ℝ) (ρ : ℕ → ℕ → ℝ) :=
  V/(e*(Nat.card G:ℝ)) * series (exponent j n) ρ

theorem coefficient_eq :
    coefficient G j n e V ρ = (V/e * series (exponent j n) ρ) / (Nat.card G:ℝ) := by
  rw [coefficient, div_mul_eq_div_div, div_mul_eq_mul_div]

/-- The local law also provides the positivity witness used by
`Family.positive`. -/
structure FullInput (L : Family X n j) (e V : ℝ) where
  localProb : ℕ → ℕ → ℝ
  mass : ℝ
  real_pos : 0 < V
  mass_pos : 0 < mass
  probability : LocalLaw localProb
  product : HasProd (fun p : Nat.Primes ↦ localProb p 0) mass
  estimates : CountingInput L .all e V (law localProb mass)

def FullInput.rho (J : FullInput L e V) := law J.localProb J.mass

theorem FullInput.positive (J : FullInput L e V) (G : Type*) [Finite G] [Nonempty G]
    (he : 0 < e) : 0 < coefficient G j n e V J.rho := by
  rw [coefficient_eq]
  exact div_pos (L.positive J.real_pos he J.probability J.mass_pos J.product)
    (by exact_mod_cast Nat.card_pos)

structure SplitInput (L : Family X n j) (e V : ℝ) where
  all : FullInput L e V
  first : ℕ → ℕ → ℝ
  second : ℕ → ℕ → ℝ
  one : CountingInput L .one e V first
  other : CountingInput L .other e V second

theorem SplitInput.signs (J : SplitInput L e V) (G : Type*) [Finite G] [Nonempty G]
    (he : 0 < e) :
    0 ≤ coefficient G j n e V J.first ∧
    0 ≤ coefficient G j n e V J.second ∧
    coefficient G j n e V J.all.rho =
      coefficient G j n e V J.first + coefficient G j n e V J.second := by
  obtain ⟨ha,hb,h⟩ := L.split (J.all.estimates.arguments he) (J.one.arguments he)
    (J.other.arguments he)
  rw [coefficient_eq,coefficient_eq,coefficient_eq,← add_div]
  exact ⟨div_nonneg ha (Nat.cast_nonneg _),div_nonneg hb (Nat.cast_nonneg _),
    congrArg (· / (Nat.card G:ℝ)) h⟩

/-- The analytic and geometric inputs are independent. In particular,
a restricted count needs no new estimate for the repeated pairs. -/
theorem distinct_transfer [Finite G] [Nonempty G]
    (M : Symmetries X G (kernel ∘ L.F)) (he : 0 < e)
    (Sol : ℤ → Prop) (aff : X → Prop) (B : Finset X)
    (haff : ∀ x, ¬ aff x → x ∈ B)
    (hSol : ∀ d, Sol d ↔ ∃ x, aff x ∧ kernel (L.F x) = d)
    (hc : CollisionBound j L.H L.F M) (h : CountingInput L a e V ρ) :
    MainTerm (count Sol a.accept) (coefficient G j n e V ρ) ((j:ℝ)/n) := by
  let : Fintype G := Fintype.ofFinite G
  rw [coefficient_eq,Nat.card_eq_fintype_card]
  refine asymptotic_of_collision M L.pos L.dimension L.gap L.radial L.pointwise L.growth
    (L.arguments a) Sol a.accept aff B haff hSol ?_ hc (h.arguments he)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  intro x
  rw [L.arguments_full a T hT,Real.rpow_natCast,and_comm]

end BeyondBox.GranvilleTwists
