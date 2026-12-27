module

public import BeyondBox.MultiplierMoment.Intervals

/-!
# Counting periods and dyadic levels
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

variable {q : ℕ} {L : Finset ℤ}

theorem target_progression (hq : 0 < q) (hL : Interval L) (z : ℤ) :
    |(((L.filter fun r => z ≡ r [ZMOD q]).card : ℝ) - L.card / (q : ℝ))| ≤ 1 := by
  obtain ⟨x, y, h, rfl⟩ := hL
  have ht := slice_approx (show Interval (Ioc (x-z) (y-z)) from
    ⟨_, _, sub_le_sub h le_rfl, rfl⟩) hq
  have hc : (Ioc (x-z) (y-z)).card = (Ioc x y).card := by
    rw [Int.card_Ioc, Int.card_Ioc]
    congr 1; omega
  rw [slice_card hq, hc] at ht
  suffices he : ((Ioc x y).filter fun r => z ≡ r [ZMOD q]).card =
      ((Ioc (x-z) (y-z)).filter fun r => (q : ℤ) ∣ r).card by rw [he]; exact ht
  apply card_bij (fun r _ => r-z)
  · intro r hr
    obtain ⟨hr, he⟩ := mem_filter.mp hr
    have := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega), Int.modEq_iff_dvd.mp he⟩
  · intro r _ s _ he
    omega
  intro r hr
  obtain ⟨hr, hd⟩ := mem_filter.mp hr
  have := mem_Ioc.mp hr
  exact ⟨r+z, mem_filter.mpr ⟨mem_Ioc.mpr (by omega),
    Int.modEq_iff_dvd.mpr (by rwa [add_sub_cancel_right])⟩, add_sub_cancel_right _ _⟩


theorem dyadic_height {X : ℕ} {T : ℝ} (ht : Cost X T) (hx : 0 < X) :
    ∃ H : ℕ, X < 2 ^ H ∧ (H : ℝ) ≤ 2 * T := by
  refine ⟨Nat.log 2 X + 1, Nat.lt_pow_succ_log_self (by decide) _, ?_⟩
  have h1 : (2 : ℝ) ^ Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  have h2 := Real.log_le_log (by positivity) (h1.trans
    (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)))
  rw [Real.log_pow] at h2
  have h3 := ht.harm _ le_rfl
  unfold BeyondBox.Pairs.Targets.height at h3
  rw [Nat.cast_add, Nat.cast_one]
  nlinarith [ht.one, Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]

end BeyondBox.MultiplierMoment
