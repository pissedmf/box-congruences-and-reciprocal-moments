module

public import BeyondBox.MultiplierMoment.Grid
public import BeyondBox.MultiplierMoment.Progression

/-!
# Very long targets and exceptional multipliers under the sampled-band estimate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment


variable {q M N K X : ℕ} {I J L : Finset ℤ} {T B τ : ℝ}

theorem long_error (hq : 0 < q) (hL : Interval L) (a : ℤ) (I J : Finset ℤ) :
    |value (discrepancy q a) I J L| ≤ (I.card : ℝ) * J.card := by
  have hh (u v : ℤ) : |∑ r ∈ L, discrepancy q a u v r| ≤ 1 := by
    simp only [discrepancy, indicator, sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul,
      ← mul_div_assoc, mul_one]
    exact target_progression hq hL _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun u _ => ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (fun v _ => hh u v)).trans_eq (by simp)

theorem no_large_exceptions (hq : 0 < q) (hq' : q ≤ N ^ 2) (hn : 1 < N) (hk : N ^ 4 < K)
    (M : ℕ) :
    exceptions q M N K (D q M N K / Real.log N) = ∅ := by
  have hp : (1 : ℝ) < N := by exact_mod_cast hn
  have hx := Real.log_pos hp
  have hu : Real.log N ≤ (N : ℝ)^2 := by
    have he := Real.log_le_sub_one_of_pos (zero_lt_one.trans hp)
    nlinarith
  have h1 : (q : ℝ) * Real.log N ≤ K := by
    refine (mul_le_mul (show (q : ℝ) ≤ (N : ℝ)^2 by exact_mod_cast hq') hu
      hx.le (by positivity)).trans ?_
    rw [← pow_add]
    exact_mod_cast hk.le
  refine eq_empty_of_forall_notMem fun a ha => ?_
  obtain ⟨_, I, J, L, hi, hj, hl, h⟩ := mem_filter.mp ha
  apply (not_le.mpr h)
  refine (long_error hq hl.1 a I J).trans ?_
  have hi' := (card_le_card hi.2).trans_eq (card_initial M)
  have hj' := (card_le_card hj.2).trans_eq (card_initial N)
  refine (mul_le_mul (Nat.cast_le.mpr hi') (Nat.cast_le.mpr hj') (by positivity)
    (by positivity)).trans ?_
  rw [D, div_div, le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem selected_exception (ht : 0 ≤ τ)
    (hb : ∀ I J L, InWindow I M → InWindow J N → InWindow L K →
      |mean q I J L - D q I.card J.card L.card| ≤ τ / 2)
    (hv : ∀ I J L : ℕ → Finset ℤ, (∀ a ∈ units q, InWindow (I a) M) →
      (∀ a ∈ units q, InWindow (J a) N) → (∀ a ∈ units q, InWindow (L a) K) →
      ∑ a ∈ units q, value (fluctuation q a) (I a) (J a) (L a) ^ 2 ≤ B) :
    ((exceptions q M N K τ).card : ℝ) * (τ / 2)^2 ≤ B := by
  have h (a : ℕ) : ∃ I J L, InWindow I M ∧ InWindow J N ∧ InWindow L K ∧
      (a ∈ exceptions q M N K τ → τ < |value (discrepancy q a) I J L|) := by
    by_cases ha : a ∈ exceptions q M N K τ
    · obtain ⟨_, I, J, L, hi, hj, hl, he⟩ := mem_filter.mp ha
      exact ⟨I, J, L, hi, hj, hl, fun _ => he⟩
    exact ⟨initial M, initial N, initial K, ⟨interval_initial _, Subset.refl _⟩,
      ⟨interval_initial _, Subset.refl _⟩, ⟨interval_initial _, Subset.refl _⟩,
      fun h' => (ha h').elim⟩
  choose I J L h using h
  refine le_trans ?_ (hv I J L (fun a _ => (h a).1) (fun a _ => (h a).2.1)
    (fun a _ => (h a).2.2.1))
  have hu : exceptions q M N K τ ⊆ units q := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu
    (fun _ _ _ => sq_nonneg _))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨hi, hj, hl, he⟩ := h a
  have hh := he ha
  rw [value_discrepancy] at hh
  rw [value_fluctuation, ← sq_abs ((F q a (I a) (J a) (L a) : ℝ) - mean q (I a) (J a) (L a))]
  have hu := hh.trans_le (abs_sub_le _ (mean q (I a) (J a) (L a)) _)
  exact pow_le_pow_left₀ (by positivity) (by linarith [hb _ _ _ hi hj hl]) _

end BeyondBox.MultiplierMoment
