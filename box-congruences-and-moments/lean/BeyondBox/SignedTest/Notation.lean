module

public import BeyondBox.SignedTest.Tests

/-!
# Original exponents and normalized averages
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open Filter Real MultiplierMoment

variable {N M K q : ℕ} {a σ : ℤ} {b C ε c : ℝ} {p : ℤ × ℤ}

/-- Unpacking the auxiliary power used in the induction. -/
theorem scale_iff (hN : 0 < N) :
    Scale N M K q a C (radius N b) ↔
      (N:ℝ)/C ≤ M ∧ (M:ℝ) ≤ C*N ∧ (q:ℝ) ≤ (N:ℝ)^(2-2*b) ∧
      (N:ℝ)^(10*b) ≤ K ∧ 0 < q ∧ IsCoprime a (q:ℤ) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [Real.rpow_sub hN',Real.rpow_two,le_div_iff₀ (by positivity),
    show (N:ℝ)^(2*b) = radius N b ^ 4 by rw [scale_power]; push_cast; ring_nf,
    show (N:ℝ)^(10*b) = radius N b ^ 20 by rw [scale_power]; push_cast; ring_nf]
  exact ⟨fun h => ⟨h.lo,h.hi,h.modulus,h.length,h.qpos,h.cop⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩⟩

theorem hard_iff (hN : 0 < N) (hK : 0 < K) :
    Hard N K q (radius N b) ↔ (N:ℝ)^(1-b/2) < (q:ℝ)/K := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [Hard,radius,Real.rpow_sub hN',Real.rpow_one,div_lt_div_iff₀
    (by positivity) (by positivity),mul_comm (K:ℝ)]

theorem outer_eq (hN : 0 < N) :
    outer N (radius N b) = (N:ℝ)^(2-b) := by
  rw [outer,scale_power,Real.rpow_sub (show 0 < (N:ℝ) by positivity),Real.rpow_two,
    show b/2*(2:ℕ) = b by push_cast; ring]

theorem width_eq (N K : ℕ) (b c : ℝ) :
    width K (radius N b) c = c*K*(N:ℝ)^(-b) := by
  rw [width,scale_power,show b/2*(2:ℕ) = b by push_cast; ring,
    Real.rpow_neg (by positivity),div_eq_mul_inv]

/-- The averages with their actual denominators. Use `fun σ x => σ*x`
for the one-sided test and `fun _ x => |x|` for the two-sided test. -/
def MeanTest (bound : ℤ → ℝ → ℝ) : Prop :=
  ∀ (b C ε c : ℝ), Parameters b C ε c → ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
    ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, ∀ (M K q : ℕ) (a : ℤ),
      Scale N M K q a C (radius N b) → Hard N K q (radius N b) →
      let G := testSet (radius N b) c N K q a σ
      bound σ ((∑ p ∈ G, primitiveValue ε M N K q a σ p)/G.card) ≤ e

theorem meanTest_iff (hg : Populated) (bound : ℤ → ℝ → ℝ)
    (hdiv : ∀ σ x y, 0 < y → bound σ (x/y) = bound σ x/y) :
    MeanTest bound ↔ Test bound := by
  constructor
  · intro h b C ε c hp σ hσ e he
    filter_upwards [h b C ε c hp σ hσ e he,hg b C ε c hp σ hσ] with N ht hG
    intro M K q a hd hx
    have hpos : (0:ℝ) < (testSet (radius N b) c N K q a σ).card :=
      Nat.cast_pos.mpr (card_pos.mpr (hG M K q a hd hx))
    have hh := ht M K q a hd hx
    change bound σ ((∑ p ∈ testSet (radius N b) c N K q a σ,
      primitiveValue ε M N K q a σ p)/(testSet (radius N b) c N K q a σ).card) ≤ e at hh
    rw [hdiv _ _ _ hpos,div_le_iff₀ hpos] at hh
    exact hh
  · intro h b C ε c hp σ hσ e he
    filter_upwards [h b C ε c hp σ hσ e he,hg b C ε c hp σ hσ] with N ht hG
    intro M K q a hd hx
    have hpos : (0:ℝ) < (testSet (radius N b) c N K q a σ).card :=
      Nat.cast_pos.mpr (card_pos.mpr (hG M K q a hd hx))
    change bound σ ((∑ p ∈ testSet (radius N b) c N K q a σ,
      primitiveValue ε M N K q a σ p)/(testSet (radius N b) c N K q a σ).card) ≤ e
    rw [hdiv _ _ _ hpos,div_le_iff₀ hpos]
    exact ht M K q a hd hx

end BeyondBox.SignedTest
