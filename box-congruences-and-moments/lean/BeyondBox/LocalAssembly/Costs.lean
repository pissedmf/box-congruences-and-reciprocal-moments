module

public import BeyondBox.LocalAssembly.Scale

/-!
# Uniform comparison of all error scales to the fair-coin failure probability
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh Real Filter

variable {k s Q X K : ℕ} {D L δ η ρ V B : ℝ}

structure Costs (k s Q X : ℕ) (V B D L δ η : ℝ) : Prop where
  small : Small k s D δ η L
  control : fee k * V * L ^ (-precision k) ≤ V * B * allowance η L
  power : exp (3*L/4) ≤ Q * V * B * allowance η L
  marked : 15 * X / L ^ rank k D ≤ Q * V * B * allowance η L
  first : charge k * (1+blockConstant k s) * (Q*V*B) * L^(-(η/3)) ≤ Q*V*B * allowance η L
  double : exp (3*L/4) + 2^k * (Q * V) * B * L^(-(η/2)) ≤ Q * V * B * allowance η L

theorem cost_bounds (h : Small k s D δ η L) (hL : 1 ≤ L) (hv : 0 ≤ V) (hb : 0 ≤ B)
    (hx : (X:ℝ) ≤ 5 * factor k * exp L)
    (he : exp L * L ^ (-costExponent k D) ≤ Q * V * B * L ^ (-η))
    (hz : L ^ (-costExponent k 0) ≤ B * L ^ (-η)) : Costs k s Q X V B D L δ η := by
  have hl := zero_lt_one.trans_le hL
  have hn : L ^ (-η) ≤ allowance η L :=
    le_trans (le_add_of_nonneg_right (by positivity)) h.both
  have hd : 0 ≤ (Q:ℝ) * V * B := by positivity
  refine ⟨h, ?_, (h.tiny.trans he).trans (mul_le_mul_of_nonneg_left hn hd), ?_, ?_, ?_⟩
  · calc
      fee k * V * L ^ (-precision k) ≤ L * V * L ^ (-precision k) := by
        gcongr
        exact h.fee
      _ = V * L ^ (-costExponent k 0) := by
        rw [mul_comm L, mul_assoc, mul_comm L, ← Real.rpow_add_one hl.ne',
          show -precision k + 1 = -costExponent k 0 by unfold precision costExponent; ring]
      _ ≤ V * (B * allowance η L) :=
        mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left hn hb)) hv
      _ = _ := (mul_assoc _ _ _).symm
  · have hr : L ^ (-(rank k D:ℝ)) ≤ L ^ (-costExponent k D) :=
      rpow_le_rpow_of_exponent_le hL (neg_le_neg (Nat.le_ceil _))
    rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hl.le]
    have hf := factor_large k
    calc
      _ ≤ 15 * (5 * factor k * exp L) * L ^ (-costExponent k D) := by gcongr
      _ = (15 * (5 * factor k)) * (exp L * L ^ (-costExponent k D)) := by ring
      _ ≤ (15 * (5 * factor k)) * (Q * V * B * L ^ (-η)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = Q * V * B * ((15 * (5 * factor k)) * L ^ (-η)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.marked hd
  · rw [mul_comm _ (Q * V * B), mul_assoc]
    exact mul_le_mul_of_nonneg_left h.first hd
  · refine (add_le_add (h.tiny.trans he) le_rfl).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.both hd)
    ring

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}

theorem costs_eventually (hK : 0 < K) (hρ : 0 ≤ ρ)
    (hη : 0 < η) (hη' : η < 1/16) (hl : ∀ i, ρ + 8 * η ≤ α i)
    (hu : ∀ i, α i ≤ 1/2) (s : ℤ) (D : ℝ) (hd : 0 ≤ δ) :
    ∀ᶠ L : ℝ in atTop, ∀ {Q X : ℕ} {I : ι → Segment} {M : ι → ℝ},
      Setup Q X I M α s D L ρ η → Costs (Fintype.card ι) s.natAbs Q X (realVolume I)
        (primaryRate K α ρ η L) D L δ η := by
  have h₁ : η ≤ 1 := by linarith
  filter_upwards [small_eventually (Fintype.card ι) s.natAbs D hd hη hη',
    secondary_savings hK hρ hη h₁ hl hu D 0,
    secondary_savings hK hρ hη h₁ hl hu 0 0] with L hs he hm
  intro Q X I M z
  have hh := z.h.volume_lower (by rw [z.hl]; exact z.positive)
  rw [z.hl] at hh
  have hx := z.h.scale_pos
  have hg : exp L = scale Q M := (congrArg exp z.hl).symm.trans (exp_log hx)
  have h0 := (hm 1 1 zero_le_one (by simp)).1
  simp only [one_mul] at h0
  refine cost_bounds hs z.one z.volume_pos.le (failureRate_mem _ _).1 z.e.upper ?_ h0
  rw [hg]
  exact (he _ _ (mul_nonneg (Nat.cast_nonneg _) z.volume_pos.le) hh).1

end BeyondBox.LocalAssembly
