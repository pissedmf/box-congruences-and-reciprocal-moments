module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# Uniform positive density in the finite sieve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Filter Topology
variable {ι : Type*} {ρ : ι → ℝ}

theorem finite_tail (hs : Summable ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset ι, ∀ W : Finset ι, Disjoint T W → ∑ i ∈ W, ρ i ≤ ε := by
  have hh := hs.hasSum
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 hh (ε/2) (by positivity))
  refine ⟨T,fun W hw => ?_⟩
  have ha := hT T le_rfl
  have hb := hT (T ∪ W) subset_union_left
  simp only [Real.dist_eq, abs_lt, sum_union hw] at ha hb
  linarith

theorem one_sub_sum (hρ : ∀ i, 0 ≤ ρ i) (hρ' : ∀ i, ρ i < 1) (T : Finset ι) :
    1 - ∑ i ∈ T, ρ i ≤ ∏ i ∈ T, (1 - ρ i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have ht : 0 ≤ ∑ j ∈ T, ρ j := sum_nonneg fun j _ => hρ j
    exact le_trans (by nlinarith [hρ i])
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hρ' i).le))

theorem product_lower (hρ : ∀ i, 0 ≤ ρ i) (hρ' : ∀ i, ρ i < 1) (hs : Summable ρ) :
    ∃ u : ℝ, 0 < u ∧ ∀ T : Finset ι, u ≤ ∏ i ∈ T, (1 - ρ i) := by
  obtain ⟨T,hT⟩ := finite_tail hs (show (0 : ℝ) < 1/2 by norm_num)
  have hp (S : Finset ι) : 0 < ∏ i ∈ S, (1 - ρ i) :=
    prod_pos fun i _ => sub_pos.mpr (hρ' i)
  refine ⟨(∏ i ∈ T, (1 - ρ i)) * (1/2), mul_pos (hp T) (by norm_num), fun W => ?_⟩
  have ha : (1 : ℝ)/2 ≤ ∏ i ∈ W \ T, (1 - ρ i) := by
    refine le_trans ?_ (one_sub_sum hρ hρ' _)
    linarith [hT (W \ T) (disjoint_sdiff_self_right)]
  calc
    _ ≤ (∏ i ∈ T, (1 - ρ i)) * ∏ i ∈ W \ T, (1 - ρ i) :=
      mul_le_mul_of_nonneg_left ha (hp T).le
    _ = ∏ i ∈ W ∪ T, (1 - ρ i) := by
      rw [← prod_union disjoint_sdiff_self_right]
      congr 1
      ext i
      simp
      tauto
    _ ≤ ∏ i ∈ W, (1 - ρ i) := by
      exact prod_le_prod_of_subset_of_le_one₀ subset_union_left
        (fun i _ => sub_nonneg.mpr (hρ' i).le) (fun i _ _ => sub_le_self _ (hρ i))

end BeyondBox.WeightedDiagonal

namespace BeyondBox.WeightedDiagonal

open Filter
variable {ι α : Type*} {ρ : ι → ℝ} {A C : ℝ} {d : ℕ}

def survivors (B : Finset α) (bad : ι → α → Prop) (T : Finset ι) : Finset α :=
  B.filter fun x => ∀ i ∈ T, ¬bad i x

theorem sieve_loss (B : Finset α) (bad : ι → α → Prop) (T U : Finset ι) :
    (survivors B bad T).card ≤
      (survivors B bad U).card + ∑ i ∈ U \ T, (B.filter (bad i)).card := by
  let W := (U \ T).biUnion fun i => B.filter (bad i)
  have hi : survivors B bad T ⊆ survivors B bad U ∪ W := by
    intro x hx
    obtain ⟨hb,ht⟩ := mem_filter.mp hx
    by_cases hu : ∀ i ∈ U, ¬ bad i x
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,hu⟩)
    · push Not at hu
      obtain ⟨i,hu',hx'⟩ := hu
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,
        mem_sdiff.mpr ⟨hu',fun h => ht i h hx'⟩,mem_filter.mpr ⟨hb,hx'⟩⟩)
  exact (card_le_card hi).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

/-- Finite-cutoff lattice counting is needed only for one cutoff, fixed
before the height grows. The density lower bound is uniform in that cutoff. -/
theorem sieve_positive (B : ℝ → Finset α) (bad : ι → α → Prop)
    (cut : ℝ → Finset ι) (hρ : ∀ i, 0 ≤ ρ i) (hρ' : ∀ i, ρ i < 1) (hs : Summable ρ)
    (ha : 0 < A) (hc : 0 < C)
    (hlattice : ∀ T : Finset ι, ∀ᶠ H : ℝ in atTop,
      A * (∏ i ∈ T, (1 - ρ i)) * H^d ≤ (survivors (B H) bad T).card)
    (hboxes : ∀ᶠ H : ℝ in atTop, ∀ i ∈ cut H,
      ((B H).filter (bad i)).card ≤ C * ρ i * H^d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ H : ℝ in atTop,
      c * H^d ≤ (survivors (B H) bad (cut H)).card := by
  obtain ⟨u,hu,hU⟩ := product_lower hρ hρ' hs
  obtain ⟨T,hT⟩ := finite_tail hs (show 0 < (A*u/2)/C by positivity)
  refine ⟨A*u/2,by positivity,?_⟩
  filter_upwards [hlattice T,hboxes,eventually_gt_atTop (0 : ℝ)] with H hL hB hH
  have hgood : A * u * H^d ≤ (survivors (B H) bad T).card :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hU T) ha.le)
      (by positivity)).trans hL
  have hcost : (∑ i ∈ cut H \ T, (((B H).filter (bad i)).card : ℝ)) ≤ A*u/2 * H^d := by
    refine le_trans (sum_le_sum fun i hi => hB i (mem_sdiff.mp hi).1) ?_
    rw [← sum_mul, ← mul_sum]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (hT _ disjoint_sdiff_self_right)
  have hraw := Nat.cast_le (α := ℝ) |>.mpr (sieve_loss (B H) bad T (cut H))
  rw [Nat.cast_add, Nat.cast_sum] at hraw
  linarith only [hgood,hcost,hraw]

end BeyondBox.WeightedDiagonal
