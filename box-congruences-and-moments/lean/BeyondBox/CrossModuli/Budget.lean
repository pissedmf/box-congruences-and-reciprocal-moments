module

public import BeyondBox.CrossModuli.Mean

/-!
# A two-stage cutoff for the prime losses
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.CrossModuli

open scoped Topology


def Tail (L : ℕ) (C : ℝ) : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, L < p) → ∑ p ∈ S, (C/p)^2 ≤ 1/2000

theorem eventual_tail (C : ℝ) : ∀ᶠ L : ℕ in atTop, Tail L C := by
  have h : Summable (fun p : ℕ => (C/p)^2) := by
    simpa only [div_eq_mul_inv,mul_pow,inv_pow] using
      ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).mul_left (C^2)
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp h (1/2000) (by norm_num)
  filter_upwards [eventually_ge_atTop (s.sup id)] with L hL
  intro t ht
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  exact (hs t (disjoint_left.mpr fun {p} hp hp' =>
    (ht p hp).not_ge ((le_sup (f:=id) hp').trans hL))).le

def rate (C : ℝ) (N p : ℕ) : ℝ := if p ≤ N then 16/p else C/p

structure Budget (L : ℕ) (R : ℕ → ℝ) : Prop where
  inv : ∀ p : ℕ, (p:ℝ)⁻¹ ≤ R p
  total : ∀ S : Finset ℕ, (∀ p ∈ S, L < p) → ∑ p ∈ S, (R p)^2 ≤ 1/1000

theorem Budget.nonneg {L R} (h : Budget L R) (p : ℕ) : 0 ≤ R p :=
  (by positivity : 0 ≤ (p:ℝ)⁻¹).trans (h.inv p)

theorem combine {L N : ℕ} {C : ℝ} (h : Tail L 16) (hC : 16 ≤ C) (hk : Tail N C) :
    Budget L (rate C N) := by
  constructor
  · intro p
    rw [← one_div, rate]
    split <;> exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · intro S hs
    rw [← sum_filter_add_sum_filter_not S (fun p => p ≤ N)]
    have h₁ : ∑ p ∈ S with p ≤ N, (rate C N p)^2 ≤ 1/2000 := by
      refine le_trans ?_ (h (S.filter fun p => p ≤ N) (fun p hp => hs p (mem_filter.mp hp).1))
      apply le_of_eq
      exact sum_congr rfl fun p hp => by rw [rate, ite_eq_left (mem_filter.mp hp).2]
    have h₂ : ∑ p ∈ S with ¬ p ≤ N, (rate C N p)^2 ≤ 1/2000 := by
      refine le_trans ?_ (hk (S.filter fun p => ¬ p ≤ N) (fun p hp => lt_of_not_ge (mem_filter.mp hp).2))
      apply le_of_eq
      exact sum_congr rfl fun p hp => by rw [rate, ite_eq_right (mem_filter.mp hp).2]
    linarith

end BeyondBox.CrossModuli
