module

public import BeyondBox.MultiplierMoment.Intervals
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Disjoint families and the dyadic maximal inequality
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

variable {W M H : ℕ} {I : Finset ℤ}

/-- Empty blocks may be repeated. The nonempty blocks are disjoint. -/
structure Family (W : ℕ) (s : Finset ℕ) (A : ℕ → Finset ℤ) : Prop where
  valid : ∀ i ∈ s, Interval (A i)
  inside : ∀ i ∈ s, A i ⊆ initial W
  separate : ∀ i ∈ s, ∀ j ∈ s, ∀ z, z ∈ A i → z ∈ A j → i = j

theorem Family.rescale {s A} (h : Family W s A) {d : ℕ} (hd : 0 < d) :
    Family (W / d) s (fun i => slice d (A i)) := by
  refine ⟨fun i hi => (h.valid i hi).pull hd, fun i hi => ?_, ?_⟩
  · exact (slice_mono hd (h.inside i hi)).trans (slice_initial hd _).subset
  intro i hi j hj z h1 h2
  exact h.separate i hi j hj _ ((mem_slice hd).mp h1) ((mem_slice hd).mp h2)

theorem Family.total {s A} (h : Family W s A) :
    ∑ i ∈ s, (A i).card ≤ W := by
  have he : (s : Set ℕ).PairwiseDisjoint A := by
    intro i hi j hj hn
    exact disjoint_left.mpr fun a h1 h2 => hn (h.separate i hi j hj a h1 h2)
  rw [← card_biUnion he]
  exact (card_le_card (biUnion_subset.mpr h.inside)).trans_eq (card_initial _)

theorem endpoints (hI : Interval I) (hi : I ⊆ initial W) :
    ∃ u v : ℕ, u ≤ v ∧ v ≤ W ∧ I = Ioc (u : ℤ) v := by
  rcases I.eq_empty_or_nonempty with he | ⟨r, hr⟩
  · exact ⟨0, 0, le_rfl, Nat.zero_le _, by simp [he]⟩
  obtain ⟨x, y, h, rfl⟩ := hI
  have h1 := mem_Ioc.mp hr
  have h2 := mem_initial.mp (hi (show x + 1 ∈ Ioc x y from mem_Ioc.mpr (by omega)))
  have h3 := mem_initial.mp (hi (show y ∈ Ioc x y from mem_Ioc.mpr (by omega)))
  refine ⟨x.toNat, y.toNat, by omega, by omega, ?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ x), Int.toNat_of_nonneg (by omega : 0 ≤ y)]

def dyad (W t j : ℕ) : Finset ℤ :=
  Ioc ((j * 2 ^ t : ℕ) : ℤ) (min W ((j + 1) * 2 ^ t) : ℕ)

theorem dyad_family (W t : ℕ) : Family W (range (W + 1)) (dyad W t) := by
  constructor
  · intro j _
    by_cases h : j * 2 ^ t ≤ W
    · refine ⟨_, _, ?_, rfl⟩
      exact_mod_cast le_min h (Nat.mul_le_mul_right (2 ^ t) (Nat.le_succ j))
    have he : dyad W t j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have := mem_Ioc.mp hz
      omega
    exact ⟨0, 0, le_rfl, by simp [he]⟩
  · intro j _ z hz
    have := mem_Ioc.mp hz
    exact mem_initial.mpr (by omega)
  intro i _ j _ z hi hj
  have h1 := mem_Ioc.mp hi
  have h2 := mem_Ioc.mp hj
  rcases lt_trichotomy i j with h | h | h
  · have := Nat.mul_le_mul_right (2 ^ t) (show i + 1 ≤ j from h)
    omega
  · exact h
  have := Nat.mul_le_mul_right (2 ^ t) (show j + 1 ≤ i from h)
  omega

def trunc (n t : ℕ) := n / 2 ^ t * 2 ^ t

theorem trunc_le (n t : ℕ) : trunc n t ≤ n := Nat.div_mul_le_self _ _

theorem trunc_step (n t : ℕ) :
    trunc n t = trunc n (t + 1) ∨
      ∃ j ≤ n, trunc n (t + 1) = j * 2 ^ t ∧ trunc n t = (j + 1) * 2 ^ t := by
  let u := n / 2 ^ t
  have he : trunc n (t + 1) = (u / 2 * 2) * 2 ^ t := by
    rw [trunc, pow_succ, ← Nat.div_div_eq_div_mul]
    unfold u; ring
  have h1 := Nat.mod_add_div u 2
  have h2 := Nat.mod_lt u (show 0 < 2 by decide)
  have hn : u ≤ n := Nat.div_le_self _ _
  change u * 2 ^ t = _ ∨ _
  by_cases h : u % 2 = 0
  · left
    rw [he]
    exact congrArg (fun x => x * 2 ^ t) (by omega : u = u / 2 * 2)
  right
  refine ⟨u / 2 * 2, by omega, he, ?_⟩
  change u * 2 ^ t = _
  exact congrArg (fun x => x * 2 ^ t) (by omega : u = u / 2 * 2 + 1)

/-- Successive prefix sums of one additive observable. -/
structure Prefixes (g : Finset ℤ → ℝ) : Prop where
  zero : g ∅ = 0
  add : ∀ u v : ℕ, u ≤ v → g (Ioc (u : ℤ) v) = g (initial v) - g (initial u)

theorem prefix_max {g : Finset ℤ → ℝ} (hg : Prefixes g) (hW : W < 2 ^ H) (hM : M ≤ W) :
    g (initial M) ^ 2 ≤ H * ∑ t ∈ range H, ∑ j ∈ range (W + 1), g (dyad W t j) ^ 2 := by
  let w (t : ℕ) := g (initial (trunc M t))
  have hh (t : ℕ) : (w (t+1) - w t)^2 ≤
      ∑ j ∈ range (W + 1), g (dyad W t j) ^ 2 := by
    rcases trunc_step M t with h | ⟨j, hj, h1, h2⟩
    · rw [show w t = w (t+1) by unfold w; rw [h], sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun _ _ => sq_nonneg _
    have hx := (trunc_le M t).trans hM
    rw [h2] at hx
    have he : dyad W t j = Ioc ((trunc M (t + 1) : ℕ) : ℤ) (trunc M t) := by
      rw [dyad, min_eq_right hx, h1, h2]
    have ht : trunc M (t+1) ≤ trunc M t := by
      rw [h1, h2]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    refine le_trans ?_ (single_le_sum (s := range (W + 1)) (f := fun j => g (dyad W t j)^2)
      (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le (hj.trans hM))))
    rw [he, hg.add _ _ ht]
    exact le_of_eq (by unfold w; ring)
  have hr := sq_sum_le_card_mul_sum_sq (s := range H) (f := fun t => w (t+1) - w t)
  have ht : w H = 0 := by
    have he : trunc M H = 0 := by simp [trunc, Nat.div_eq_of_lt (hM.trans_lt hW)]
    unfold w
    rw [he, show initial 0 = ∅ by simp [initial], hg.zero]
  have hz : w 0 = g (initial M) := by simp [w, trunc]
  rw [sum_range_sub w, ht, hz, zero_sub, neg_sq, card_range] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => hh t) (Nat.cast_nonneg _))

theorem interval_max {g : Finset ℤ → ℝ} (hg : Prefixes g) (hW : W < 2 ^ H)
    (hI : Interval I) (hi : I ⊆ initial W) :
    g I ^ 2 ≤ 4 * H * ∑ t ∈ range H, ∑ j ∈ range (W+1), g (dyad W t j)^2 := by
  obtain ⟨u, v, huv, hv, rfl⟩ := endpoints hI hi
  rw [hg.add _ _ huv]
  have ha := prefix_max hg hW (huv.trans hv)
  have hb := prefix_max hg hW hv
  nlinarith [sq_nonneg (g (initial v) + g (initial u))]

theorem maximal_lift {α : Type*} {B : ℝ} (s : Finset α) (g : α → Finset ℤ → ℝ)
    (hg : ∀ a, Prefixes (g a)) (hW : W < 2 ^ H)
    (h : ∀ (u : Finset ℕ) (A : ℕ → Finset ℤ), Family W u A →
      (∑ i ∈ u, ∑ a ∈ s, g a (A i) ^ 2) ≤ B)
    (I : α → Finset ℤ) (hi : ∀ a ∈ s, Interval (I a) ∧ I a ⊆ initial W) :
    (∑ a ∈ s, g a (I a)^2) ≤ 4 * (H : ℝ)^2 * B := by
  refine (sum_le_sum fun a ha => interval_max (hg a) hW (hi a ha).1 (hi a ha).2).trans ?_
  rw [← mul_sum, sum_comm]
  have ht (t : ℕ) (_ : t ∈ range H) :
      (∑ a ∈ s, ∑ j ∈ range (W + 1), g a (dyad W t j) ^ 2) ≤ B := by
    rw [sum_comm]
    exact h _ _ (dyad_family W t)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum ht) (by positivity)).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

end BeyondBox.MultiplierMoment
