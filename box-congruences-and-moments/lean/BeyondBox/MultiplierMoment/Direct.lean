module

public import BeyondBox.MultiplierMoment.Variance
public import BeyondBox.MultiplierMoment.Bias
public import BeyondBox.MultiplierMoment.Functional

/-!
# The two direct estimates, uniformly on subintervals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment


open Filter

theorem direct_bounds {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ q M N K : ℕ, 0 < q → q ≤ X → M ≤ X → N ≤ X → K ≤ X →
      ∀ I J L : Finset ℤ, InWindow I M → InWindow J N → InWindow L K →
        |mean q I J L - D q I.card J.card L.card| ≤
          (X : ℝ)^ε * ((M : ℝ) * N + ((M : ℝ) + N + 1) * K) / q ∧
        (∑ a ∈ units q, ((F q a I J L : ℝ) - mean q I J L)^2) ≤
          (q.totient : ℝ) * (X : ℝ)^ε * (D q M N K + (K : ℝ)^2) := by
  filter_upwards [eventually_cost 4 20 512 he, eventually_ge_atTop 2] with X h hx
  obtain ⟨T, hT, ht⟩ := h
  intro q M N K hq hq' _ _ hk I J L hi hj hl
  have : NeZero q := ⟨hq.ne'⟩
  have hB : q * q * K < X ^ 4 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hq' hq') hk).trans_lt ?_
    rw [← sq, ← pow_succ]
    exact pow_lt_pow_right₀ hx (by decide)
  have hB' : q ≤ X ^ 4 := hq'.trans (Nat.le_self_pow (by decide : 4 ≠ 0) X)
  have h1 := (card_le_card hi.2).trans_eq (card_initial M)
  have h2 := (card_le_card hj.2).trans_eq (card_initial N)
  constructor
  · refine (bias_initial_windows (hT.mono hB') hi.1 hj.1 hl.1 h1 h2 hl.2).trans ?_
    have he' : T ^ 5 ≤ (X : ℝ)^ε := le_trans (by
      linarith [pow_le_pow_right₀ hT.one (by decide : (5 : ℕ) ≤ 20), pow_pos hT.pos 5]) ht
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he' (by positivity))
      (Nat.cast_nonneg _)
  have ha : Admissible I J M N K := ⟨hi.1, hj.1, h1, h2, .inl ⟨hi.2, hj.2⟩⟩
  refine (variance hT hB' hB ha hl.2).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    (by unfold D; positivity)

end BeyondBox.MultiplierMoment
