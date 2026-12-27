module

public import BeyondBox.LocalTitchmarsh.Weights
public import BeyondBox.SiftTuples.Double
public import BeyondBox.MarkedComparison.CramerBound
public import BeyondBox.MarkedComparison.Inputs

/-!
# Applying the last-variable sieve to double failures
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.MarkedComparison
open BeyondBox.SiftTuples (SieveBox)
open Real

variable {ι : Type*} [Fintype ι] {Q : ℕ} {I : ι → Segment} {s : ℤ} {z : ℝ}
    {D : Finset (State Q I)} {a : WeightInput Q I s z}

structure Exceptional (D : Finset (State Q I)) (a : WeightInput Q I s z) where
  box : SieveBox ι ℕ (Fin 8)
  u : State Q I → ι → ℕ
  v : State Q I → ℕ
  d : (ι → ℕ) → ℕ
  injective : Function.Injective fun t => (u t, v t)
  product : ∀ t, (∏ j, t.val j) = d (u t) * v t
  K : ℕ
  c : ℕ
  r : ℕ
  w : ℕ
  ε : ℝ
  occupied : ∀ t ∈ D, box.large.failsAll K (v t)
  other : ∀ t ∈ D, ∀ i, (box.rest i).failsAll K (u t i)
  size : 0 < c
  wide : 2 * r ≤ c
  divisor : ∀ y : ι → ℕ, (∀ i, y i ∈ Ico (box.rest i).a (box.rest i).b) →
    0 < d y * s.natAbs ∧ d y * s.natAbs < 2 ^ r
  extra : ∀ t ∈ D, ∀ p ∈ box.large.extra, p < ((d (u t) : ℤ) * v t + s).natAbs
  accurate : box.large.Accuracy K ε
  accurate_rest : ∀ i, (box.rest i).Accuracy K ε
  cutoff : 1 < w
  small : displacement w (a.X * s.natAbs) ≤ 1/2

namespace Exceptional

variable (e : Exceptional D a)

def cost := a.powerCost + e.box.budget e.K e.c (log a.X) (8 * (1 + 4 * log e.w)) e.ε

theorem weight_le (t : State Q I) : ν s t ≤ 8 * (1 + 4 * log e.w) := by
  have hn := Nat.mul_pos (mem_Ioc.mp (a.product t.val t.prop)).1 a.hs
  have ht := tail_bound (s := s) e.cutoff.le hn ((displacement_mono e.w hn
    (Nat.mul_le_mul_right _ (mem_Ioc.mp (a.product t.val t.prop)).2)).trans e.small)
  have hl := (model_mem (S := BeyondBox.MarkedComparison.small e.w) small_prime s (∏ i, t.val i)).2
  have hu := (displacement_mono e.w hn
    (Nat.mul_le_mul_right _ (mem_Ioc.mp (a.product t.val t.prop)).2)).trans e.small
  rw [model_identity a.hQ a.hs]
  have hmul := mul_le_mul_of_nonneg_left hu (cramer_nonneg (S := BeyondBox.MarkedComparison.small e.w) small_prime)
  linarith only [hl, hmul, (abs_le.mp ht).1, cramer_le e.cutoff]

theorem mass : (∑ t ∈ D, (μ s t + ν s t)) ≤ e.cost := by
  have he (t : State Q I) :
      ((e.d (e.u t):ℤ) * e.v t + s).natAbs = shiftedValue s t.val := by
    have hp := (mem_Ioc.mp (a.shifted t.val t.prop)).1
    unfold shiftedValue at hp ⊢
    rw [e.product] at hp ⊢
    push_cast at hp ⊢
    omega
  refine e.box.double_failure D e.u e.v e.d s e.injective e.occupied e.other e.size e.wide
    e.divisor e.extra e.accurate e.accurate_rest (μ s) (ν s) (log_natCast_nonneg _)
    (by have := log_natCast_nonneg e.w; positivity) ?_ (fun t _ => e.weight_le t) ?_
  · intro t _ h
    rw [he] at h
    rw [μ, mangoldtValue, ArithmeticFunction.vonMangoldt_apply_prime h]
    exact log_le_log (by exact_mod_cast h.pos)
      (Nat.cast_le.mpr (mem_Ioc.mp (a.shifted t.val t.prop)).2)
  · refine le_trans ?_ a.powerError
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ
      (D.filter fun t => ¬Nat.Prime ((e.d (e.u t):ℤ) * e.v t + s).natAbs))
      (fun _ _ _ => abs_nonneg _))
    refine sum_le_sum fun t ht => ?_
    have h := (mem_filter.mp ht).2
    rw [he] at h
    rw [orderedPrime, primeLog, ite_eq_right h, sub_zero]
    exact le_abs_self _

end Exceptional

end BeyondBox.LocalTitchmarsh
