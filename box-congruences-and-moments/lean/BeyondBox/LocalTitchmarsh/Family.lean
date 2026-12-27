module

public import BeyondBox.LocalTitchmarsh.Accounting
public import BeyondBox.LocalTitchmarsh.Savings
public import BeyondBox.LocalTitchmarsh.Local

/-!
# Uniform bounds for observation and mass over all choices of rectangles
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

variable {α β γ τ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty τ]
    {K : (ℕ → τ) → α → β → ℝ} {J : (ℕ → τ) → α → γ → ℝ}
    {F D : Finset α} {k Q s : ℕ} {μ ν : α → ℝ} {B V z : ℝ}
    {m : α → ℕ} {label : α → δ} {box : τ → α → Prop} {W : ℕ → τ → δ → ℝ}

/-- The prime observations, including all atoms at once. -/
theorem budget_law
    (hb : ∀ g, Budget k s Q V B z μ ν F D (K g) (J g))
    (hread : ∀ g, ∃ decode : β → Option (ℕ × δ),
      ∀ t b, K g t b ≠ 0 → decode b = observe m (fun q => box (g q)) label t)
    (hmodel : ∀ q ∈ Ico Q (2 * Q), ∀ X : τ, ∀ A : Finset δ,
      ∑ y ∈ A, |(∑ t, if m t = q ∧ box X t ∧ label t = y then ν t else 0) -
        W q X y| ≤ V * B) :
    ∑ q ∈ Ico Q (2 * Q), ⨆ X : τ, ∑' y,
      |(∑ t, if m t = q ∧ box X t ∧ label t = y then μ t else 0) - W q X y| ≤
        (14 + 4 * blockConstant k s) * (Q * V * B) := by
  refine (joint_classes (fun g => (hb g).primary) hread (fun g => (hb g).norm)
    hmodel).trans_eq ?_
  rw [Nat.card_Ico, show 2 * Q - Q = Q by omega]
  ring

theorem budget_count {T : ℕ → τ → ℝ}
    (hb : ∀ g, Budget k s Q V B z μ ν F D (K g) (J g))
    (hread : ∀ g, ∃ decode : β → Option (ℕ × δ),
      ∀ t b, K g t b ≠ 0 → decode b = observe m (fun q => box (g q)) label t)
    (hmodel : ∀ q ∈ Ico Q (2 * Q), ∀ X : τ,
      |(∑ t, if m t = q ∧ box X t then ν t else 0) - T q X| ≤ V * B) :
    ∑ q ∈ Ico Q (2 * Q), ⨆ X : τ, |(∑ t, if m t = q ∧ box X t then μ t else 0) - T q X| ≤
      (14 + 4 * blockConstant k s) * (Q * V * B) := by
  have hd (g) : ∃ f : β → Option (ℕ × Unit), ∀ t b, K g t b ≠ 0 →
      f b = observe m (fun q => box (g q)) (fun _ => ()) t := by
    obtain ⟨d, h⟩ := hread g
    refine ⟨fun b => (d b).map fun y => (y.1, ()), ?_⟩
    intro t b ht
    dsimp only
    rw [h t b ht]
    unfold observe
    split <;> rfl
  refine (local_count (fun g => (hb g).primary) hd (fun g => (hb g).norm) hmodel).trans_eq ?_
  rw [Nat.card_Ico, show 2 * Q - Q = Q by omega]
  ring

open Filter

variable {ι : Type*} [Fintype ι]

/-- One constant works on all dyadic blocks and with arbitrary subbox endpoints.
Set ρ equal to zero when using the scalar count. -/
theorem family_saving (s : ℕ) {n : ℕ} (hn : 0 < n) (a : ι → ℝ) {ρ η ε : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 < η) (hη' : η ≤ 1)
    (hl : ∀ i, ρ + 8 * η ≤ a i) (hu : ∀ i, a i ≤ 1/2)
    (he : 3 * Fintype.card ι * η < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, ∀ P : ℝ, 0 ≤ P →
      (14 + 4 * blockConstant (Fintype.card ι) s) * (P * primaryRate n a ρ η L) ≤
        c * P * L ^ (-(∑ i, a i) + Fintype.card ι * ρ + ε) := by
  obtain ⟨b, hb, h⟩ := primary_rate_upper hn a hρ hη hη' hl hu he
  have hc := blockConstant_pos (Fintype.card ι) s
  refine ⟨(14 + 4 * blockConstant (Fintype.card ι) s) * b, by positivity, ?_⟩
  filter_upwards [h] with L ht
  intro P hp
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hp) (by positivity :
    0 ≤ 14 + 4 * blockConstant (Fintype.card ι) s)).trans_eq ?_
  ring

end BeyondBox.LocalTitchmarsh
