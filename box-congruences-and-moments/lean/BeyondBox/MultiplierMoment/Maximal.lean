module

public import BeyondBox.MultiplierMoment.Bands
public import BeyondBox.MultiplierMoment.Functional
public import BeyondBox.MultiplierMoment.Progression

/-!
# Simultaneous maximal inequality on the initial window
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open Filter

variable {q X M N K H : ℕ} {I J L : ℕ → Finset ℤ} {T R : ℝ}

/-- The interval choices may depend on the multiplier. -/
theorem maximal [NeZero q] (ht : Cost X T) (hq : q ≤ X) (hr : 0 ≤ R) (h : Variation X R)
    (hM : M ≤ X) (hN : N ≤ X) (hK : K ≤ X) (hX : X < 2 ^ H)
    (hI : ∀ a ∈ units q, InWindow (I a) M)
    (hJ : ∀ a ∈ units q, InWindow (J a) N)
    (hL : ∀ a ∈ units q, InWindow (L a) K) :
    (∑ a ∈ units q, value (fluctuation q a) (I a) (J a) (L a) ^ 2) ≤
      (4 * (H : ℝ) ^ 2) ^ 3 * (q.totient * (T ^ 7 * R ^ 3) * D q M N K) := by
  refine three_max (fun a : ℕ => fluctuation q a) (units q)
    (hM.trans_lt hX) (hN.trans_lt hX) (hK.trans_lt hX) ?_ I J L hI hJ hL
  intro S A hs U C hu V E hv
  have hh := disjoint_second ht hq hr h hM hN hK hs hu hv
  simpa only [sum_product, value_fluctuation] using hh

/-- A selector formulation of the mean square of the supremum. -/
def MaxBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ q M N K : ℕ, 0 < q → q ≤ X →
    M ≤ X → N ≤ X → K ≤ X → ∀ I J L : ℕ → Finset ℤ,
    (∀ a ∈ units q, InWindow (I a) M) → (∀ a ∈ units q, InWindow (J a) N) →
    (∀ a ∈ units q, InWindow (L a) K) →
      (∑ a ∈ units q, value (fluctuation q a) (I a) (J a) (L a) ^ 2) ≤
        (q.totient : ℝ) * (X : ℝ) ^ ε * D q M N K

theorem variation_maximal (hb : UniformVariation) : MaxBound := by
  intro ε he
  filter_upwards [eventually_cost 1 13 (16 ^ 3) (by positivity : 0 < ε / 2),
    hb (ε / 6) (by positivity), eventually_gt_atTop 0] with X hc hs hx
  obtain ⟨T, ht, hc⟩ := hc
  rw [pow_one] at ht
  have hv : 0 < (X : ℝ) := by positivity
  obtain ⟨H, hH, hH'⟩ := dyadic_height ht hx
  intro q M N K hq hqx hm hn hk I J L hi hj hl
  have : NeZero q := ⟨hq.ne'⟩
  have hp := ht.pos
  have hd : 0 ≤ D q M N K := by unfold D; positivity
  refine (maximal ht hqx (by positivity) hs hm hn hk hH hi hj hl).trans ?_
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg H) hH' 2
  have h2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1
    (by norm_num : (0 : ℝ) ≤ 4)) 3
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  have h3 : ((X : ℝ) ^ (ε / 6)) ^ 3 = (X : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_mul_natCast hv.le]
    congr 1
    norm_num; ring
  have h4 := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ (q.totient : ℝ) * (X : ℝ) ^ (ε / 2) * D q M N K)
  rw [h3, show (X : ℝ) ^ ε =
    (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2) by rw [← Real.rpow_add hv, add_halves]]
  linarith

end BeyondBox.MultiplierMoment
