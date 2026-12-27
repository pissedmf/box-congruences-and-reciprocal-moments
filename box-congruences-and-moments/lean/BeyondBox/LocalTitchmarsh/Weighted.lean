module

public import BeyondBox.LocalTitchmarsh.Accounting
public import BeyondBox.LocalTitchmarsh.PowerSaving
public import BeyondBox.LocalTitchmarsh.Local

/-!
# Dropping proper prime powers uniformly over every choice of subboxes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open scoped ArithmeticFunction.vonMangoldt

variable {κ : Type*} [Fintype κ] {Ω : Finset (κ → ℕ)} {s : ℤ} {X : ℕ}

def mangoldtValue (s : ℤ) (x : κ → ℕ) := Λ (shiftedValue s x)

def orderedPrime (s : ℤ) (x : κ → ℕ) := primeLog (shiftedValue s x)

theorem powers_on_domain (t : ℕ) (hX : 0 < X)
    (hN : ∀ x ∈ Ω, (∏ i, x i) ∈ Ioc 0 X)
    (hY : ∀ x ∈ Ω, shiftedValue s x ∈ Ioc 0 X) :
    (∑ x : Ω, |mangoldtValue s x.val - orderedPrime s x.val|) ≤
      multiplicityBudget (Fintype.card κ) t X * (2 * √(X : ℝ) * Real.log X) :=
  le_trans (le_of_eq (sum_attach Ω (fun x => |mangoldtValue s x - orderedPrime s x|)))
    (higher_prime_powers Ω t hX hN hY)

variable {α β γ τ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty τ]
    {K : (ℕ → τ) → α → β → ℝ} {J : (ℕ → τ) → α → γ → ℝ} {F D : Finset α}
    {k Q r : ℕ} {μ μ' ν : α → ℝ} {B V z : ℝ}
    {m : α → ℕ} {label : α → δ} {box : τ → α → Prop} {T : ℕ → τ → ℝ}

/-- One bound for both Λ and the logarithmically weighted prime indicator.
Loss from excision is charged only once on the original tuple space. -/
theorem weighted_count
    (hb : ∀ g, Budget k r Q V B z μ ν F D (K g) (J g))
    (hread : ∀ g, ∃ decode : β → Option (ℕ × δ),
      ∀ t b, K g t b ≠ 0 → decode b = observe m (fun q => box (g q)) label t)
    (hmodel : ∀ q ∈ Ico Q (2 * Q), ∀ X : τ,
      |(∑ t, if m t = q ∧ box X t then ν t else 0) - T q X| ≤ V * B)
    (he : ∑ t, |μ t - μ' t| ≤ Q * V * B) :
    ∑ q ∈ Ico Q (2 * Q), ⨆ X : τ, |(∑ t, if m t = q ∧ box X t then μ' t else 0) - T q X| ≤
      (15 + 4 * blockConstant k r) * (Q * V * B) := by
  have hd (g) : ∃ f : β → Option (ℕ × Unit), ∀ t b, K g t b ≠ 0 →
      f b = observe m (fun q => box (g q)) (fun _ => ()) t := by
    obtain ⟨d, h⟩ := hread g
    refine ⟨fun b => (d b).map fun y => (y.1, ()), ?_⟩
    intro t b ht
    dsimp only
    rw [h t b ht]
    unfold observe
    split <;> rfl
  have hn (g) : recordNorm (fullRecord (K g) F) μ' ν ≤
      (14 + 4 * blockConstant k r) * (Q * V * B) := by
    have hk := (hb g).primary
    have ht := (record_stability hk.full_nonneg hk.full_row μ μ' ν).trans he
    linarith only [(hb g).norm, (abs_le.mp ht).1]
  refine (local_count (fun g => (hb g).primary) hd hn hmodel).trans_eq ?_
  rw [Nat.card_Ico, show 2 * Q - Q = Q by omega]
  ring

end BeyondBox.LocalTitchmarsh
