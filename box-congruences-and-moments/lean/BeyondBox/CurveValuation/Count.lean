module

public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Countable coefficient fields and summable weights
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CurveValuation

variable {K : Type} [Field K]

inductive Expression (α : Type)
  | var : α → Expression α
  | unit : Expression α
  | sum : Expression α → Expression α → Expression α
  | neg : Expression α → Expression α
  | prod : Expression α → Expression α → Expression α
  | inv : Expression α → Expression α
  deriving Countable

def Expression.value (s : Set K) : Expression s → K
  | .var x => x
  | .unit => 1
  | .sum a b => value s a + value s b
  | .neg a => -value s a
  | .prod a b => value s a * value s b
  | .inv a => (value s a)⁻¹

theorem closure_countable {s : Set K} (hs : s.Countable) :
    Countable (Subfield.closure s) := by
  have : Countable s := hs
  have g : (Set.range (Expression.value s)).Countable := Set.countable_range _
  refine g.mono ?_
  intro x hx
  induction hx using Subfield.closure_induction with
  | mem x h => exact ⟨.var ⟨x,h⟩,rfl⟩
  | one => exact ⟨.unit,rfl⟩
  | add x y _ _ h g =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := g
    exact ⟨.sum a b,rfl⟩
  | neg x _ h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨.neg a,rfl⟩
  | mul x y _ _ h g =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := g
    exact ⟨.prod a b,rfl⟩
  | inv x _ h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨.inv a,rfl⟩

theorem weights (α : Type) [Countable α] :
    ∃ w : α → ℝ, (∀ x, 0 < w x) ∧ (∀ s : Finset α, ∑ x ∈ s, w x ≤ 2) := by
  let := Encodable.ofCountable α
  refine ⟨fun x => ((1:ℝ)/2)^Encodable.encode x,fun x => by positivity,?_⟩
  intro s
  have h := summable_geometric_two.sum_le_tsum (s.image Encodable.encode) (by
    intro n _
    positivity)
  rw [tsum_geometric_two,sum_image (Encodable.encode_injective.injOn)] at h
  exact h

end BeyondBox.CurveValuation
