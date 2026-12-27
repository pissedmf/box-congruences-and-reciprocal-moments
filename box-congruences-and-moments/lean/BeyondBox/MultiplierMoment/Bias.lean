module

public import BeyondBox.MultiplierMoment.Principal
public import BeyondBox.MultiplierMoment.Endpoint
public import BeyondBox.MultiplierMoment.Initial
public import BeyondBox.Hyperbola.Mass

/-!
# The exact mean on a complete period and the uniform bias estimate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open BeyondBox.Pairs
open BeyondBox.Pairs.Size
open Filter

variable {q M N K : ℕ} {I J L : Finset ℤ} {T : ℝ}

theorem mean_sum_single (q : ℕ) (I J L : Finset ℤ) :
    mean q I J L = ∑ r ∈ L, avgSingle q I J r := by
  simp only [mean, sum_single, avgSingle]
  rw [sum_comm, sum_div]

theorem full_avg (hq : 0 < q) (r : ℤ) :
    avgSingle q (initial q) (initial q) r =
      ∑ u ∈ segmentN q, if ((q.gcd u : ℕ) : ℤ) ∣ r then (q.gcd u : ℝ) else 0 := by
  have hφ := Nat.totient_pos.mpr hq
  have hs (a : ℕ) (ha : a ∈ units q) :
      single q a (initial q) (initial q) r =
        ∑ u ∈ segmentN q, if ((q.gcd u : ℕ) : ℤ) ∣ r then (q.gcd u : ℝ) else 0 := by
    simp only [single, initial_sum]
    refine sum_congr rfl fun u _ => ?_
    have he (v : ℕ) : a * (u : ℤ) * v ≡ r [ZMOD q] ↔ Hyperbola.congr a r q (u,v) :=
      ⟨fun h => Int.modEq_iff_dvd.mp h.symm, fun h => (Int.modEq_iff_dvd.mpr h).symm⟩
    simp_rw [he]
    rw [sum_boole, Hyperbola.complete_row hq (unit_rep ha), Nat.cast_ite, Nat.cast_zero]
  rw [avgSingle, sum_congr rfl hs, sum_const, nsmul_eq_mul, units_card, mul_div_cancel_left₀]
  positivity

theorem gcd_mass (hq : 0 < q) :
    ∑ u ∈ segmentN q, (q.gcd u : ℝ) ≤ (q : ℝ) * q.divisors.card := by
  rw [Hyperbola.gcd_sum hq]
  refine (sum_le_sum (g := fun _ => (q : ℝ)) fun d hd => ?_).trans_eq ?_
  · refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le d))
      (Nat.cast_nonneg (q / d))).trans_eq ?_
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  rw [sum_const, nsmul_eq_mul, mul_comm]

/-- This is the complete-period formulation of the sum over the local densities. -/
theorem full_error (hq : 0 < q) (hL : Interval L) :
    |(∑ r ∈ L, avgSingle q (initial q) (initial q) r) - (q : ℝ) * L.card| ≤
      (q : ℝ) * q.divisors.card := by
  simp_rw [full_avg hq]
  rw [sum_comm, show (q : ℝ) * L.card = ∑ _u ∈ segmentN q, (L.card : ℝ) by
    rw [sum_const, nsmul_eq_mul, segment_card], ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (gcd_mass hq))
  refine sum_le_sum fun u _ => ?_
  have hp := Nat.gcd_pos_of_pos_left u hq
  have hv : (0 : ℝ) < q.gcd u := by positivity
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← slice_card hp]
  have hh := mul_le_mul_of_nonneg_right (slice_approx hL hp) hv.le
  rwa [one_mul, ← abs_of_pos hv, ← abs_mul, abs_of_pos hv, sub_mul, div_mul_cancel₀ _ hv.ne'] at hh

theorem bias_gcd [NeZero q] (hT : Cost q T) (hI : Interval I) (hJ : Interval J) (hL : Interval L) :
    |mean q I J L - D q I.card J.card L.card| ≤
      T ^ 4 * ((I.card : ℝ) + J.card) / q * (∑ r ∈ L, (Hyperbola.common r q : ℝ)) +
      T * ((I.card : ℝ) * J.card) / q := by
  have hq := NeZero.pos q
  let c := (I.card : ℝ) / q * (J.card / (q : ℝ))
  have hc : 0 ≤ c := by unfold c; positivity
  rw [mean_sum_single]
  refine (abs_sub_le _ (c * ∑ r ∈ L, avgSingle q (initial q) (initial q) r) _).trans ?_
  apply add_le_add
  · rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun r _ => avgSingle_error hT hI hJ r
  have he : D q I.card J.card L.card = c * ((q : ℝ) * L.card) := by
    unfold D c; field_simp
  rw [he, ← mul_sub, abs_mul, abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left ((full_error hq hL).trans
    (mul_le_mul_of_nonneg_left (hT.tau _ le_rfl) (Nat.cast_nonneg q))) hc).trans_eq ?_
  unfold c; field_simp

theorem bias_initial_windows [NeZero q] (hT : Cost q T) (hI : Interval I) (hJ : Interval J)
    (hL : Interval L) (hi : I.card ≤ M) (hj : J.card ≤ N) (hl : L ⊆ initial K) :
    |mean q I J L - D q I.card J.card L.card| ≤
      T ^ 5 * ((M : ℝ) * N + ((M : ℝ) + N + 1) * K) / q := by
  have hq := NeZero.pos q
  have ht := hT.pos
  have hsum := gcd_cost hq L K (fun d hd => by
    have hp := Nat.pos_of_mem_divisors hd
    exact (le_div_iff₀ (by positivity : 0 < (d : ℝ))).mp (slice_le hp hl))
  have hu := hsum.trans (mul_le_mul_of_nonneg_right (hT.tau _ le_rfl) (Nat.cast_nonneg K))
  refine (bias_gcd hT hI hJ hL).trans ?_
  calc
    _ ≤ T ^ 4 * ((M : ℝ) + N + 1) / q * (T * K) + T ^ 5 * ((M : ℝ) * N) / q := by
      have h1 : (I.card : ℝ) + J.card ≤ (M : ℝ) + N + 1 :=
        (add_le_add (Nat.cast_le.mpr hi) (Nat.cast_le.mpr hj)).trans (by linarith)
      have h2 : T ≤ T ^ 5 := le_self_pow₀ hT.one (by decide)
      have h3 : 0 ≤ ∑ r ∈ L, (Hyperbola.common r q : ℝ) := sum_nonneg fun _ _ => by positivity
      gcongr
    _ = _ := by ring

theorem biasBound : BiasBound := by
  intro ε he
  filter_upwards [eventually_cost 1 5 1 he] with X h
  obtain ⟨T, hT, ht⟩ := h
  rw [pow_one] at hT
  rw [one_mul] at ht
  intro q M N K hq h _ _ _
  have : NeZero q := ⟨hq.ne'⟩
  have hh := bias_initial_windows (hT.mono h) (interval_initial M) (interval_initial N)
    (interval_initial K) (card_initial M).le (card_initial N).le (Subset.refl _)
  rw [card_initial, card_initial, card_initial] at hh
  exact hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity))
    (Nat.cast_nonneg q))

end BeyondBox.MultiplierMoment
