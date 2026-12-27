module

public import BeyondBox.LocalTitchmarsh.WeightBound
public import BeyondBox.LocalTitchmarsh.IntegerModel
public import BeyondBox.LocalTitchmarsh.Data

/-!
# The same arithmetic weights in the analytic, sieve and observation estimates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.MarkedComparison
open Real
open scoped ArithmeticFunction.vonMangoldt

variable {ι : Type*} [Fintype ι] {Q : ℕ} {I : ι → Segment} {s : ℤ}

theorem model_identity (hq : 0 < Q) (hs : 0 < s.natAbs) (t : State Q I) :
    ν s t = integerWeight s (∏ i, t.val i) := by
  have hn : 0 < ∏ i, t.val i := prod_pos fun i _ => positive_entry hq t.prop i
  rw [integerWeight_eq hn hs, Fintype.prod_option]
  rfl

theorem μ_nonneg (s : ℤ) (t : State Q I) : 0 ≤ μ s t :=
  ArithmeticFunction.vonMangoldt_nonneg

theorem ν_nonneg (hq : 0 < Q) (hs : 0 < s.natAbs) (t : State Q I) : 0 ≤ ν s t := by
  rw [model_identity hq hs]
  exact weight_nonneg _ _

/-- Numerical hypotheses for controlling a proper prime power and for comparing
the size of W to log(N+s) on a prime. -/
structure WeightInput (Q : ℕ) (I : ι → Segment) (s : ℤ) (z : ℝ) where
  hQ : 0 < Q
  hs : 0 < s.natAbs
  X : ℕ
  depth : ℕ
  positive : 0 < X
  product : ∀ x ∈ ambient Q I, (∏ i, x i) ∈ Ioc 0 X
  shifted : ∀ x ∈ ambient Q I, shiftedValue s x ∈ Ioc 0 X
  L : ℝ
  A : ℝ
  large : 1 ≤ L
  nonneg : 0 ≤ A
  logProduct : ∀ t : State Q I, log (((∏ i, t.val i) * s.natAbs : ℕ) : ℝ) ≤ A * L
  logPrime : ∀ t : State Q I, L / 2 ≤ log (shiftedValue s t.val)
  scale : overlapConstant A * L ^ (-(1:ℝ)/2) ≤ z

namespace WeightInput

variable {z : ℝ} (d : WeightInput Q I s z)

def powerCost :=
  multiplicityBudget (Fintype.card (Option ι)) d.depth d.X * (2 * √(d.X : ℝ) * log d.X)

theorem powerError :
    (∑ t : State Q I, |μ s t - orderedPrime s t.val|) ≤ d.powerCost :=
  powers_on_domain d.depth d.positive d.product d.shifted

theorem overlap (F : Finset (State Q I)) :
    ∃ r : State Q I → ℝ, (∀ t, 0 ≤ r t) ∧
      (∀ t ∈ F, ν s t ≤ z * μ s t ∨ μ s t ≤ r t) ∧ ∑ t ∈ F, r t ≤ d.powerCost := by
  refine ⟨fun t => |μ s t - orderedPrime s t.val|, fun _ => abs_nonneg _, ?_,
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans
      d.powerError⟩
  intro t _
  by_cases hp : (shiftedValue s t.val).Prime
  · left
    rw [model_identity d.hQ d.hs, μ, mangoldtValue, ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact overlap_ratio (Nat.mul_pos (mem_Ioc.mp (d.product t.val t.prop)).1 d.hs)
      d.large d.nonneg (d.logProduct t) d.scale (d.logPrime t)
  · right
    dsimp only
    rw [orderedPrime, primeLog, ite_eq_right hp, sub_zero]
    exact le_abs_self _

end WeightInput

end BeyondBox.LocalTitchmarsh
