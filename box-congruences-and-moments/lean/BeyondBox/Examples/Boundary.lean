module

public import BeyondBox.Examples.Rules

/-!
# Two irrationals of exponent three on opposite sides of the criterion
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

open Hyperbola

namespace Examples

variable {f : ℕ → ℚ} {β : ℝ}

variable {F : Rule}

theorem Chain.irregular (h : Chain f) (ha : tracks α f) (hl : Large f) :
    ¬ Regular α := by
  intro hr
  obtain ⟨n,hn,hk⟩ := ((hl 2 (by norm_num)).and_eventually
    (h.large.eventually (hr 1 one_pos))).exists
  rw [one_mul] at hk
  exact (hn.trans_lt (mul_lt_mul_of_pos_right hk (qpos f (n+1)))).not_ge (ha.bound n)

def Boundary (α : ℝ) := Irrational α ∧ Limit.exponent α = (3:ℝ) ∧ Repels α

/-- The example with divergent centered counts, including the
exponent and the condition on every integer denominator. -/
theorem failing : ∃ α, Boundary α ∧ ¬ Regular α ∧
    ∀ s : ℝ, 0 < s → Unbounded (statistic α s) := by
  have h := chain alternating
  obtain ⟨α,ha⟩ := h.realizes
  have hr := h.repels ha alternating_slow
  exact ⟨α,⟨hr.irrational,h.three ha alternating_slow alternating_jumps,hr⟩,
    h.irregular ha alternating_large,fun _ hs => h.unbounded ha alternating_large hs⟩

theorem passing : ∃ α, Boundary α ∧ Regular α := by
  have h := chain gentle
  obtain ⟨α,ha⟩ := h.realizes
  have hr := h.repels ha gentle_quiet.slow
  exact ⟨α,⟨hr.irrational,h.three ha gentle_quiet.slow gentle_jumps,hr⟩,h.regular ha gentle_quiet⟩

theorem two (m : Mertens) (a : Tail.Mean) (u : UnitEstimate) :
    ∃ α β : ℝ, α ≠ β ∧ Boundary α ∧ Boundary β ∧ Moving α ∧
      ∀ s : ℝ, 0 < s → Unbounded (statistic β s) := by
  obtain ⟨α,hα,ha⟩ := passing
  obtain ⟨β,hβ,hb,hd⟩ := failing
  exact ⟨α,β,fun he => hb (he ▸ ha),hα,hβ,ha.moving hα.1 m a u,hd⟩

end Examples

end Endpoint

end BeyondBox.Pairs
