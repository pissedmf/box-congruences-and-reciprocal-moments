module

public import BeyondBox.MultiplierMoment.Layers

/-!
# Reassembling centred squares over arbitrary finite collections of intervals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open BeyondBox.Pairs.Hyperbola

variable {α β : Type*} {s : Finset α} {t : Finset β} {T R : ℝ} {q : ℕ}

theorem group_squares (f : α → β → ℝ) (ht : 0 ≤ T) (hs : (t.card : ℝ) ≤ T)
    (hr : 0 ≤ R) (h : ∀ j ∈ t, ∑ x ∈ s, f x j ^ 2 ≤ R) :
    ∑ x ∈ s, (∑ j ∈ t, f x j) ^ 2 ≤ T ^ 2 * R := by
  refine (sum_le_sum fun x _ => sq_sum_le_card_mul_sum_sq (s := t) (f := f x)).trans ?_
  rw [← Finset.mul_sum, sum_comm]
  have hh := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at hh
  rw [sq, mul_assoc]
  exact mul_le_mul hs (hh.trans (mul_le_mul_of_nonneg_right hs hr))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ht

theorem layer_squares (hT : Cost q T) (hq : 0 < q) (hr : 0 ≤ R) (f : α → ℕ → ℕ → ℕ → ℝ)
    (h : ∀ d ∈ q.divisors, ∀ j ∈ d.divisors, ∀ b ∈ (d / j).divisors,
      ∑ x ∈ s, f x d j b ^ 2 ≤ R) :
    ∑ x ∈ s, layers q (f x) ^ 2 ≤ T ^ 6 * R := by
  have ht := hT.pos
  unfold layers
  rw [show T ^ 6 * R = T ^ 2 * (T ^ 2 * (T ^ 2 * R)) by ring]
  refine group_squares _ ht.le (hT.tau q le_rfl) (by positivity) ?_
  intro d hd
  have hdp := Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)
  refine group_squares _ ht.le (hT.tau d hdp) (by positivity) ?_
  intro j hj
  refine group_squares _ ht.le (hT.tau _ ((Nat.div_le_self d j).trans hdp)) hr ?_
  intro b hb
  refine (sum_le_sum (g := fun x => f x d j b ^ 2) fun x _ => ?_).trans (h d hd j hj b hb)
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by
    simpa using pow_le_pow_left₀ (abs_nonneg (mu b)) (mu_le b) 2)

theorem mean_minimises (hq : 0 < q) (I J L : Finset ℤ) (c : ℝ) :
    (∑ a ∈ units q, ((F q a I J L : ℝ) - mean q I J L) ^ 2) ≤
      ∑ a ∈ units q, ((F q a I J L : ℝ) - c) ^ 2 := by
  have hp := Nat.totient_pos.mpr hq
  have he : ∑ a ∈ units q, ((F q a I J L : ℝ) - mean q I J L) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, units_card, mean,
      mul_div_cancel₀ _ (by positivity), sub_self]
  let d := mean q I J L - c
  have hh (x : ℝ) : (x - c)^2 = (x - mean q I J L)^2 +
      ((x - mean q I J L) * (2 * d) + d^2) := by unfold d; ring
  simp_rw [hh]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, he, zero_mul, zero_add]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

/-- Aggregate any finite family of levels. This applies both to single boxes and, with
a sum over disjoint blocks, to the maximal theorem. -/
theorem from_levels [NeZero q] (hT : Cost q T) (I J L : α → Finset ℤ) (hr : 0 ≤ R)
    (h : ∀ d ∈ q.divisors, ∀ j ∈ d.divisors, ∀ b ∈ (d / j).divisors,
      (∑ x ∈ s, moment (q / d) (slice (j * b) (I x)) (slice (d / j) (J x)) (slice d (L x))) ≤
        ((q / d).totient : ℝ) ^ 2 * R) :
    (∑ x ∈ s, ∑ a ∈ units q, ((F q a (I x) (J x) (L x) : ℝ) - mean q (I x) (J x) (L x)) ^ 2) ≤
      T ^ 6 * (q.totient * R) := by
  have hq := NeZero.pos q
  let c (x : α) := layers q fun d j b => density (q / d) b
    (slice (j * b) (I x)) (slice (d / j) (J x)) * unitMass (q / d) (slice d (L x))
  let g (p : α × ℕ) (d j b : ℕ) := levelError (q / d) b (slice (j * b) (I p.1))
    (slice (d / j) (J p.1)) (slice d (L p.1)) p.2
  refine (sum_le_sum fun x _ => mean_minimises hq (I x) (J x) (L x) (c x)).trans ?_
  refine le_trans ?_ (layer_squares (s := s ×ˢ units q) hT hq
    (mul_nonneg (Nat.cast_nonneg _) hr) g ?_)
  · rw [sum_product]
    refine sum_le_sum fun x _ => sum_le_sum fun a ha => ?_
    rw [layer_identity hq (unit_rep ha)]
    exact le_of_eq (by simp only [c, g, layers, levelError, mul_sub, sum_sub_distrib])
  intro d hd j hj b hb
  have hf := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)
  have hp := Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hf hq)
  rw [sum_product]
  refine (sum_le_sum fun x _ => level_variance hf b (slice (j * b) (I x))
    (slice (d / j) (J x)) (slice d (L x))).trans ?_
  rw [← sum_div, ← mul_sum, div_le_iff₀ (by positivity), mul_assoc, mul_comm R]
  exact mul_le_mul_of_nonneg_left (h d hd j hj b hb) (Nat.cast_nonneg _)

end BeyondBox.MultiplierMoment
