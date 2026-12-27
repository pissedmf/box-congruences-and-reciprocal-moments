module

public import BeyondBox.TwistLogTest.Base
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The finite weighted mean and truncation in the alternative Euler product argument
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest


private lemma subsets_containing {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) :
    {T ∈ s.powerset | p ∈ T} = (s.erase p).powerset.image (insert p) := by
  ext T
  simp only [mem_filter,mem_powerset,mem_image]
  constructor
  · rintro ⟨hT,hpT⟩
    refine ⟨T.erase p,?_,insert_erase hpT⟩
    exact fun i hi => mem_erase.mpr ⟨(mem_erase.mp hi).1,hT (mem_erase.mp hi).2⟩
  · rintro ⟨U,hU,rfl⟩
    exact ⟨insert_subset hp (hU.trans (erase_subset _ _)),mem_insert_self _ _⟩

theorem mass_containing {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) (w : ℕ → ℝ) :
    (∑ T ∈ s.powerset with p ∈ T, ∏ i ∈ T, w i) =
      w p * ∏ i ∈ s.erase p, (1+w i) := by
  have hn {T : Finset ℕ} (hT : T ∈ (s.erase p).powerset) : p ∉ T :=
    notMem_of_mem_powerset_of_notMem hT (notMem_erase _ _)
  have hinj : Set.InjOn (insert p) ((s.erase p).powerset : Set (Finset ℕ)) := by
    intro T hT U hU h
    simpa only [erase_insert (hn hT),erase_insert (hn hU)] using
      congrArg (fun V : Finset ℕ => V.erase p) h
  rw [subsets_containing hp,sum_image hinj,prod_one_add,mul_sum]
  exact sum_congr rfl fun T hT => prod_insert (hn hT)

/-- The weighted expectation of an additive observable under a finite Euler product. -/
theorem weighted_mean {s : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ p ∈ s, 0 ≤ w p)
    (g : ℕ → ℝ) :
    ∑ T ∈ s.powerset, (∏ p ∈ T, w p) * (∑ p ∈ T, g p) =
      (∏ p ∈ s, (1+w p)) * (∑ p ∈ s, w p * g p / (1+w p)) := by
  calc
    _ = ∑ p ∈ s, (∑ T ∈ s.powerset with p ∈ T, ∏ i ∈ T, w i) * g p := by
      simp only [sum_mul,sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro T hT
      have hfilter : {p ∈ s | p ∈ T} = T := by
        ext p
        rw [mem_filter]
        exact ⟨fun h => h.2,fun h => ⟨mem_powerset.mp hT h,h⟩⟩
      simp only [ite_mul,zero_mul]
      rw [← sum_filter,hfilter,mul_sum]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      have : 0 < 1+w p := by linarith [hw p hp]
      rw [mass_containing hp,← mul_prod_erase s (fun i => 1+w i) hp]
      field_simp

/-- At least half the mass survives a cutoff when the weighted mean of the
logarithm is at most half the logarithm of the cutoff. -/
theorem weight_markov {s : Finset ℕ} {w : ℕ → ℝ} {M : ℝ}
    (hp : ∀ p ∈ s, 0 < p) (hw : ∀ p ∈ s, 0 ≤ w p) (hM : 1 < M)
    (hme : ∑ p ∈ s, w p * Real.log p / (1+w p) ≤ Real.log M / 2) :
    (∏ p ∈ s, (1+w p)) / 2 ≤
      ∑ T ∈ s.powerset with (∏ i ∈ T, ((i:ℕ):ℝ)) ≤ M, ∏ p ∈ T, w p := by
  let keep (T : Finset ℕ) := (∏ i ∈ T, ((i:ℕ):ℝ)) ≤ M
  have hpoint (T : Finset ℕ) (hT : T ∈ s.powerset) :
      (∏ p ∈ T, w p) * Real.log M ≤
        (if keep T then ∏ p ∈ T, w p else 0) * Real.log M +
        (∏ p ∈ T, w p) * (∑ p ∈ T, Real.log p) := by
    have hsub := mem_powerset.mp hT
    have hw' : 0 ≤ ∏ p ∈ T, w p := prod_nonneg fun p h => hw p (hsub h)
    by_cases hk : keep T
    · rw [ite_eq_left hk]
      apply le_add_of_nonneg_right
      exact mul_nonneg hw' (sum_nonneg fun i hi =>
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ i from hp i (hsub hi))))
    · rw [ite_eq_right hk,zero_mul,zero_add]
      refine mul_le_mul_of_nonneg_left ?_ hw'
      rw [← Real.log_prod (f := fun i : ℕ => (i:ℝ)) (s := T)
        (fun i hi => Nat.cast_ne_zero.mpr (hp i (hsub hi)).ne')]
      exact Real.log_le_log (by linarith) (le_of_not_ge hk)
  have hb := sum_le_sum hpoint
  rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_filter,← prod_one_add,
    weighted_mean hw (fun p => Real.log p)] at hb
  have ht : 0 ≤ ∏ p ∈ s, (1+w p) :=
    prod_nonneg fun p hp' => add_nonneg zero_le_one (hw p hp')
  refine le_of_mul_le_mul_right ?_ (Real.log_pos hM)
  change _ ≤ (∑ T ∈ s.powerset with keep T, ∏ p ∈ T, w p) * Real.log M
  linarith [mul_le_mul_of_nonneg_left hme ht]

end BeyondBox.TwistLogTest
