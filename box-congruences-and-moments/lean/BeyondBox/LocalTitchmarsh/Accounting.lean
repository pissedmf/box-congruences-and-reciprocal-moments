module

public import BeyondBox.LocalTitchmarsh.Scale
public import BeyondBox.LocalTitchmarsh.Series

/-!
# Accounting on a dyadic block, with explicit constants in both directions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

/-- One constant works for every modulus block with the fixed shift and arity. -/
def blockConstant (k s : ℕ) : ℝ :=
  2 * Real.exp 1 * (shiftFactor k s * Real.exp ((k - 1 : ℕ) : ℝ)) +
    2 * (s + 2 : ℝ) / shiftFactor k s

theorem blockConstant_pos (k s : ℕ) : 0 < blockConstant k s := by
  have hp := shiftFactor_pos k s
  unfold blockConstant
  positivity

variable {Q k s : ℕ} {V B z : ℝ}

theorem block_upper (k s : ℕ) (hQ : 0 < Q) (hV : 0 ≤ V) :
    V * sigmaQ k s Q ≤ blockConstant k s * (Q * V) := by
  refine (mul_le_mul_of_nonneg_left (sigmaQ_upper k s hQ) hV).trans ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, blockConstant, add_mul]
  refine le_add_of_le_of_nonneg (le_of_eq (by ring)) ?_
  have hp := shiftFactor_pos k s
  positivity

theorem block_lower (k : ℕ) (hs : 0 < s) (hV : 0 ≤ V)
    (hex : ∃ q ∈ Ico Q (2 * Q), q.Coprime s) :
    (Q : ℝ) * V ≤ blockConstant k s * (V * sigmaQ k s Q) := by
  have hp := shiftFactor_pos k s
  have h := sigmaQ_lower k hs hex
  have hn : 0 ≤ sigmaQ k s Q := nonneg_of_mul_nonneg_right
    ((mul_nonneg (Nat.cast_nonneg Q) hp.le).trans h) (by positivity)
  rw [blockConstant, add_mul]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  exact le_trans (le_of_eq (by ring : (Q : ℝ) * V * shiftFactor k s =
    V * (Q * shiftFactor k s))) ((mul_le_mul_of_nonneg_left h hV).trans_eq (by ring))

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {μ ν : α → ℝ} {F D : Finset α} {K : α → β → ℝ} {J : α → γ → ℝ}

/-- The two success estimates, exceptional mass, scalar model and overlap data.
No facts about the norm or mass of the full record appear among these hypotheses. -/
structure Budget (k s Q : ℕ) (V B z : ℝ) (μ ν : α → ℝ)
    (F D : Finset α) (K : α → β → ℝ) (J : α → γ → ℝ) : Prop where
  block : 0 < Q
  volume : 0 < V
  rate : 0 ≤ B
  nonneg : 0 ≤ z
  small : z ≤ 1
  left : ∀ a, 0 ≤ μ a
  right : ∀ a, 0 ≤ ν a
  subset : D ⊆ F
  primary : Success K F
  reserve : ∀ a, ∑ b, J a b = if a ∈ F \ D then 1 else 0
  marked : recordNorm K μ ν ≤ Q * V * B * z
  fallback : recordNorm J μ ν ≤ Q * V * B * z
  double : ∑ a ∈ D, (μ a + ν a) ≤ Q * V * B * z
  model : |(∑ a ∈ F, ν a) - B * (V * sigmaQ k s Q)| ≤ Q * V * B * z
  overlap : ∃ r : α → ℝ, (∀ a, 0 ≤ r a) ∧
    (∀ a ∈ F, ν a ≤ z * μ a ∨ μ a ≤ r a) ∧ ∑ a ∈ F, r a ≤ Q * V * B * z

namespace Budget

variable (d : Budget k s Q V B z μ ν F D K J)

include d

theorem comparison :
    |(∑ a, μ a) - (∑ a, ν a)| ≤ 3 * (Q * V * B * z) ∧
    |recordNorm (fullRecord K F) μ ν - 2 * (B * (V * sigmaQ k s Q))| ≤
      (13 + 2 * blockConstant k s) * (Q * V * B * z) := by
  obtain ⟨r, hr, ho, ht⟩ := d.overlap
  exact scaled_comparison d.left d.right d.subset d.primary d.reserve
    (mul_nonneg (Nat.cast_nonneg _) d.volume.le) d.rate d.nonneg d.small
    (block_upper k s d.block d.volume.le) d.marked d.fallback d.double d.model r hr ho ht

theorem norm :
    recordNorm (fullRecord K F) μ ν ≤ (13 + 4 * blockConstant k s) * (Q * V * B) :=
  scaled_norm (mul_nonneg (Nat.cast_nonneg _) d.volume.le) d.rate d.small
    (blockConstant_pos k s).le (block_upper k s d.block d.volume.le) d.comparison.2

theorem probability (hs : 0 < s) (hex : ∃ q ∈ Ico Q (2 * Q), q.Coprime s)
    (hb : B ≤ 1) (hz : 8 * blockConstant k s * z ≤ 1)
    (hν : |(∑ a, ν a) - V * sigmaQ k s Q| ≤ Q * V * z) :
    0 < (∑ a, μ a) ∧ 0 < (∑ a, ν a) ∧
    |lawTV (fullRecord K F) μ ν - B| ≤ (18 + 2 * blockConstant k s) * blockConstant k s * B * z :=
  scaled_probability d.left d.primary (mul_pos (Nat.cast_pos.mpr d.block) d.volume) d.rate hb
    d.nonneg (blockConstant_pos k s) hz (block_lower k hs d.volume.le hex) hν
    d.comparison.1 d.comparison.2

end Budget

end BeyondBox.LocalTitchmarsh
