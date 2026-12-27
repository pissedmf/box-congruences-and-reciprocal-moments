module

public import BeyondBox.TupleBudgets.Rounding
public import BeyondBox.TupleBudgets.Mertens
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Uniform lower bound for every finite primary failure rate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

open scoped Function

theorem series_nonneg (q : ℕ) (s : ℤ) (n : ℕ) : 0 ≤ singularSeries q s n := by
  rw [singularSeries]
  split
  · refine tprod_nonneg fun p => ?_
    rw [singularFactor]
    split
    · exact (seriesFactor_pos ‹_› _ _).le
    · exact zero_le_one
  · exact le_rfl

theorem list_lower {K : ℕ} (hK : 0 < K) (n : ℕ) :
    (1/2:ℝ)^n ≤ listShare K n := by
  unfold listShare
  refine le_mul_of_one_le_right (by positivity) ?_
  have h := single_le_sum (f := fun d => (n.choose d:ℝ))
    (fun _ _ => by positivity) (mem_range.mpr hK)
  simpa using h

theorem single_lower {L : ℝ} (hL : 1 ≤ L) {K : ℕ} (hK : 0 < K)
    (J : Fin 4 → Finset ℕ) (hd : Pairwise (Disjoint on J))
    (hh : ∀ j ∈ indexedUnion J, (2:ℝ)^(j+1) ≤ L) :
    L⁻¹ ≤ ∏ r, listShare K (J r).card := by
  have hc := indexed_card hh
  rw [max_eq_right hL] at hc
  refine le_trans ?_ (prod_le_prod₀ (s := univ)
    (fun r _ => by positivity : ∀ r ∈ univ, (0:ℝ) ≤ (1/2:ℝ)^(J r).card)
    (fun r _ => list_lower hK _))
  rw [prod_pow_eq_pow_sum,one_div,inv_pow]
  let : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
  unfold indexedUnion at hc
  rw [card_biUnion (fun _ _ _ _ he => hd he)] at hc
  exact (inv_le_inv₀ (zero_lt_one.trans_le hL) (by positivity)).mpr hc

variable {ι : Type*} [Fintype ι]

theorem fair_lower {L : ℝ} (hL : 1 ≤ L) {K : ℕ} (hK : 0 < K)
    (J : ι → Fin 4 → Finset ℕ) (hd : ∀ i, Pairwise (Disjoint on J i))
    (hh : ∀ i, ∀ j ∈ indexedUnion (J i), (2:ℝ)^(j+1) ≤ L) :
    L ^ (-(Fintype.card ι:ℝ)) ≤ fairShare J K := by
  rw [Real.rpow_neg (zero_le_one.trans hL),Real.rpow_natCast,← inv_pow,
    ← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (zero_le_one.trans hL))
    (fun i _ => single_lower hL hK (J i) (hd i) (hh i))

theorem band_small (P : ProductInput) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, P.threshold ≤ L^η ∧
      (k:ℝ) * (4 * (3*P.R/P.C) / L^η) ≤ 1/2 ∧
      2 * ((k:ℝ) * (4 * (3*P.R/P.C) / L^η)) ≤ L ^ (-(η/3)) := by
  let C := 2 * ((k:ℝ) * (4 * (3*P.R/P.C)))
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop P.threshold,
    (tendsto_rpow_atTop hη).eventually_ge_atTop C,
    (tendsto_rpow_atTop (show 0 < η-η/3 by linarith)).eventually_ge_atTop C]
      with L hp ht h₀ h₁
  refine ⟨ht,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    unfold C at h₀
    linarith
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),
      ← Real.rpow_add hp, show -(η/3) + η = η-η/3 by ring]
    exact h₁

end BeyondBox.TupleBudgets
