module

public import BeyondBox.MultiplierMoment.Maximal
public import BeyondBox.MultiplierMoment.Large
public import BeyondBox.MultiplierMoment.Balanced

/-!
# The exceptional count in the full range of the conjecture
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment


open Filter

variable {q M N K : ℕ} {T B τ : ℝ}

theorem exceptional_count (hq : 0 < q) (hm : 0 < M) (hn : 0 < N) (hk : 0 < K)
    (hτ : 0 < τ) (ht : 0 ≤ T) (hb : 0 ≤ B)
    (hM : 8 * T * τ ≤ M) (hN : 8 * T * τ ≤ N) (hK : 8 * T * τ ≤ K)
    (h1 : ∀ I J L, InWindow I M → InWindow J N → InWindow L K →
      |mean q I J L - D q I.card J.card L.card| ≤
        T * ((M : ℝ) * N + ((M : ℝ) + N + 1) * K) / q)
    (h2 : ∀ I J L : ℕ → Finset ℤ, (∀ a ∈ units q, InWindow (I a) M) →
      (∀ a ∈ units q, InWindow (J a) N) → (∀ a ∈ units q, InWindow (L a) K) →
      ∑ a ∈ units q, value (fluctuation q a) (I a) (J a) (L a) ^ 2 ≤
        (q.totient : ℝ) * B * D q M N K) :
    ((exceptions q M N K (D q M N K / τ)).card : ℝ) ≤
      4 * τ ^ 2 * B * (q : ℝ) ^ 2 / ((M : ℝ) * N * K) := by
  have hD : 0 < D q M N K := by unfold D; positivity
  have h' := bias_absorbed hq hn ht hτ hM hN hK
  have he := selected_exception (by positivity : 0 ≤ D q M N K / τ)
    (fun I J L hi hj hl => (h1 I J L hi hj hl).trans
      (h'.trans_eq (by ring))) h2
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (D q M N K / τ / 2) ^ 2)
  refine he.trans ?_
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.totient_le q)) hb) hD.le
  refine hh.trans_eq ?_
  unfold D
  field_simp
  ring

private theorem eventual_budget {C ε η : ℝ} (hc : 1 ≤ C) (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      ∃ T : ℝ, Cost (N ^ 4) T ∧ 8 * T ^ 5 * Real.log N ≤ N / C ∧
        8 * T ^ 5 * Real.log N ≤ (N : ℝ)^η ∧ 4 * Real.log N ^ 2 ≤ (N : ℝ)^(ε / 2) := by
  let δ := min 1 (min (ε / 2) η)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_cost 4 6 (8 * C) hd, eventually_gt_atTop 1] with N h hn
  obtain ⟨T, ht, hh⟩ := h
  have hp := ht.pos
  have hx : (1 : ℝ) < N := by exact_mod_cast hn
  have hL := Real.log_pos hx
  have h1 := ht.harm N (Nat.le_self_pow (by decide) _)
  unfold BeyondBox.Pairs.Targets.height at h1
  have h2 : Real.log N ≤ T := by
    have hx' := Real.log_le_log (zero_lt_one.trans hx)
      (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
    linarith
  have h3 : 8 * T ^ 5 * Real.log N * C ≤ (N : ℝ)^δ := by
    refine le_trans ?_ hh
    have hcp := zero_lt_one.trans_le hc
    linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * C * T ^ 5)]
  have h4 : 8 * T ^ 5 * Real.log N ≤ (N : ℝ)^δ :=
    (le_mul_of_one_le_right (by positivity) hc).trans h3
  have h5 : 4 * Real.log N^2 ≤ (N : ℝ)^δ := by
    refine le_trans ?_ h4
    have hv := h2.trans (le_self_pow₀ ht.one (by decide : (5 : ℕ) ≠ 0))
    nlinarith [mul_le_mul_of_nonneg_right hv hL.le]
  have h6 := min_le_right (1 : ℝ) (min (ε / 2) η)
  refine ⟨T, ht, ?_, h4.trans (Real.rpow_le_rpow_of_exponent_le hx.le
    (h6.trans (min_le_right _ _))), h5.trans (Real.rpow_le_rpow_of_exponent_le hx.le
      (h6.trans (min_le_left _ _)))⟩
  rw [le_div_iff₀ (zero_lt_one.trans_le hc)]
  exact h3.trans ((Real.rpow_le_rpow_of_exponent_le hx.le (min_le_left _ _)).trans_eq
    (Real.rpow_one _))

/-- The selector estimate yields the count for the entire range q ≤ N².
Beyond N⁴ complete periods suffice even for translated subintervals. -/
theorem exceptional_units (h : MaxBound) {C ε η : ℝ} (hc : 1 ≤ C) (he : 0 < ε)
    (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ q M K : ℕ, 0 < q → q ≤ N^2 → N / C ≤ M →
      (M : ℝ) ≤ C * N → (N : ℝ)^η ≤ K →
      (K ≤ N^4 → ((exceptions q M N K (D q M N K / Real.log N)).card : ℝ) ≤
        (N : ℝ)^ε * (q : ℝ)^2 / ((M : ℝ) * N * K)) ∧
      (N^4 < K → exceptions q M N K (D q M N K / Real.log N) = ∅) := by
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h (ε / 8) (by positivity))
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop n₀, hh,
    eventual_budget hc he hη] with N hn hn' hC hT
  obtain ⟨T, ht, h1, h2, h3⟩ := hT
  intro q M K hq hq' hm hm' hk
  refine ⟨fun hk' => ?_, fun hK => no_large_exceptions hq hq' hn hK M⟩
  have : NeZero q := ⟨hq.ne'⟩
  have hp := ht.pos
  have hcp := zero_lt_one.trans_le hc
  have hx : (1 : ℝ) < N := by exact_mod_cast hn
  have hnp := zero_lt_one.trans hx
  have hM : 0 < M := Nat.cast_pos.mp ((div_pos hnp hcp).trans_le hm)
  have hK : 0 < K := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hnp η).trans_le hk)
  have hN := Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) N
  have hsq : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hn.le (by decide)
  have hM' : M ≤ N ^ 4 := by
    refine le_trans ?_ hsq
    exact_mod_cast hm'.trans ((mul_le_mul_of_nonneg_right hC hnp.le).trans_eq (sq (N : ℝ)).symm)
  have h4 := h1.trans (div_le_self hnp.le hc)
  have hv := hn₀ (N ^ 4) (hn'.trans hN) q M N K hq (hq'.trans hsq) hM' hN hk'
  refine (exceptional_count hq hM (by omega) hK (Real.log_pos hx)
    (by positivity) (by positivity : 0 ≤ ((N ^ 4 : ℕ) : ℝ) ^ (ε / 8))
    (h1.trans hm) h4 (h2.trans hk) ?_ hv).trans ?_
  · intro I J L hi hj hl
    exact bias_initial_windows (ht.mono (hq'.trans hsq)) hi.1 hj.1 hl.1
      ((card_le_card hi.2).trans_eq (card_initial M)) ((card_le_card hj.2).trans_eq (card_initial N)) hl.2
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul hnp.le, show ((4 : ℕ) : ℝ) * (ε / 8) = ε / 2 by
    norm_num; ring]
  exact (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (N : ℝ)^(ε / 2))).trans_eq
    (by rw [← Real.rpow_add hnp, add_halves])

end BeyondBox.MultiplierMoment
