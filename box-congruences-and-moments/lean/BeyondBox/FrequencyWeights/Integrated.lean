module

public import BeyondBox.FrequencyWeights.Moments
public import BeyondBox.SelbergArc.Main

/-!
# Supremum and variance estimates for arbitrary finite lists and families of blocks
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FrequencyWeights

open Pairs.Size Pairs.Variance MeasureTheory

variable {ι β γ : Type*} {M : ℕ} {p A B θ : ℝ}

/-- A first moment bound allows arbitrary choices of interval endpoints. -/
theorem discrepancy_between_of_prefix {s : Finset ι} {ξ : ι → ℝ} {u : ℝ} {F : ℝ → ℝ}
    (hF : SelbergArc.Between s ξ u p F) (y : ℝ)
    (hM : 0 < M) (hp : 1 / (M:ℝ) ≤ p) (hp1 : p ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hb : ∀ m ∈ segmentN M, ∑ h ∈ segmentN m,
        ‖∑ i ∈ s, (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖ ≤
      A*(m:ℝ) + B*(m:ℝ)^(1-θ)) :
    |F y - s.card*p| ≤
      4 * ((s.card:ℝ)/M + (1 + H M)*(A + B*p^θ)) := by
  have hpos : 0 < p := lt_of_lt_of_le (by positivity) hp
  refine (hF.discrepancy_le y hM hp hp1).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (weighted_prefix_one hpos hA hB hθ hθ' (fun _ _ => norm_nonneg _) hb) _) (by norm_num)

/-- Second moment with arbitrary endpoint choices and a bounded measurable count. -/
theorem variance_between_of_prefix {s : Finset ι} {ξ : ι → ℝ} {u : ℝ} {F : ℝ → ℝ}
    (hF : SelbergArc.Between s ξ u p F) (hg : Good F)
    (hM : 0 < M) (hp : 1 / (M:ℝ) ≤ p) (hp1 : p ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hb : ∀ m ∈ segmentN M, ∑ h ∈ segmentN m,
        ‖∑ i ∈ s, (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖^2 ≤
      A*(m:ℝ) + B*(m:ℝ)^(2-2*θ)) :
    avg (fun y => (F y - s.card*p)^2) ≤
      16 * (((s.card:ℝ)/M)^2 + (1 + 2*H M)*(A*p + B*p^(2*θ))) := by
  have hpos : 0 < p := lt_of_lt_of_le (by positivity) hp
  refine (hF.variance_le hg hM hp hp1).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (weighted_prefix_two hpos hA hB hθ hθ' (fun _ _ => sq_nonneg _) hb) _) (by norm_num)

/-- Uniform discrepancy from the first absolute moment at all frequencies
up to the chosen cutoff. The location and the translation are arbitrary. -/
theorem discrepancy_of_prefix (s : Finset ι) (ξ : ι → ℝ) (y u : ℝ)
    (hM : 0 < M) (hp : 1 / (M:ℝ) ≤ p) (hp1 : p ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hb : ∀ m ∈ segmentN M, ∑ h ∈ segmentN m,
        ‖∑ i ∈ s, (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖ ≤
      A*(m:ℝ) + B*(m:ℝ)^(1-θ)) :
    |SelbergArc.count s ξ y u p - s.card*p| ≤
      4 * ((s.card:ℝ)/M + (1 + H M)*(A + B*p^θ)) :=
  discrepancy_between_of_prefix (SelbergArc.between_count s ξ u p) y hM hp hp1 hA hB hθ hθ' hb

/-- A single-list second moment about the exact mean, over the unit interval. -/
theorem variance_of_prefix (s : Finset ι) (ξ : ι → ℝ) (u : ℝ)
    (hM : 0 < M) (hp : 1 / (M:ℝ) ≤ p) (hp1 : p ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hb : ∀ m ∈ segmentN M, ∑ h ∈ segmentN m,
        ‖∑ i ∈ s, (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖^2 ≤
      A*(m:ℝ) + B*(m:ℝ)^(2-2*θ)) :
    (∫ y, (SelbergArc.count s ξ y u p - s.card*p)^2 ∂law) ≤
      16 * (((s.card:ℝ)/M)^2 + (1 + 2*H M)*(A*p + B*p^(2*θ))) :=
  variance_between_of_prefix (SelbergArc.between_count s ξ u p) (SelbergArc.count_good s ξ u p)
    hM hp hp1 hA hB hθ hθ' hb

theorem block_sum_good (t : Finset β) (blocks : β → Finset ι) (ξ : ι → ℝ) (u p : ℝ) :
    Good (fun y => ∑ b ∈ t,
      (SelbergArc.count (blocks b) ξ y u p - (blocks b).card*p)^2) :=
  good_sum (F := fun b y => (SelbergArc.count (blocks b) ξ y u p - (blocks b).card*p)^2)
    (fun b _ => ((SelbergArc.count_good (blocks b) ξ u p).sub (good_const _)).sq)

/-- A block family needs only an aggregate bound over the family at
each frequency prefix. The finite-cutoff term retains the individual sizes. -/
theorem block_variance_of_prefix (t : Finset β) (blocks : β → Finset ι)
    (ξ : ι → ℝ) (u : ℝ)
    (hM : 0 < M) (hp : 1 / (M:ℝ) ≤ p) (hp1 : p ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hb : ∀ m ∈ segmentN M, ∑ h ∈ segmentN m, ∑ b ∈ t,
        ‖∑ i ∈ blocks b, (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖^2 ≤
      A*(m:ℝ) + B*(m:ℝ)^(2-2*θ)) :
    (∫ y, ∑ b ∈ t, (SelbergArc.count (blocks b) ξ y u p - (blocks b).card*p)^2 ∂law) ≤
      16 * ((∑ b ∈ t, (((blocks b).card:ℝ)/M)^2) + (1 + 2*H M)*(A*p + B*p^(2*θ))) := by
  have hpos : 0 < p := lt_of_lt_of_le (by positivity) hp
  rw [integral_finsetSum t (fun b _ =>
    ((SelbergArc.count_good (blocks b) ξ u p).sub (good_const ((blocks b).card*p))).sq.int)]
  refine (sum_le_sum fun b _ => SelbergArc.variance_le (blocks b) ξ u hM hp hp1).trans ?_
  rw [← mul_sum, sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (weighted_blocks_of_prefix hpos hA hB hθ hθ' hb) _) (by norm_num)

/-- Integrate the sum of the squared discrepancies over all blocks and levels.
The moment term is paid once per level. -/
theorem levels_variance_of_prefix (levels : Finset γ) (t : γ → Finset β)
    (blocks : γ → β → Finset ι) (ξ : ι → ℝ) (u : ℝ)
    (hM : 0 < M) (hp : 1 / (M:ℝ) ≤ p) (hp1 : p ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hb : ∀ l ∈ levels, ∀ m ∈ segmentN M, ∑ h ∈ segmentN m, ∑ b ∈ t l,
        ‖∑ i ∈ blocks l b, (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖^2 ≤
      A*(m:ℝ) + B*(m:ℝ)^(2-2*θ)) :
    (∫ y, ∑ l ∈ levels, ∑ b ∈ t l,
      (SelbergArc.count (blocks l b) ξ y u p - (blocks l b).card*p)^2 ∂law) ≤
      16 * ((∑ l ∈ levels, ∑ b ∈ t l, (((blocks l b).card:ℝ)/M)^2) +
        levels.card*((1 + 2*H M)*(A*p + B*p^(2*θ)))) := by
  rw [integral_finsetSum levels (fun l _ => (block_sum_good (t l) (blocks l) ξ u p).int)]
  refine (sum_le_sum fun l hl => block_variance_of_prefix (t l) (blocks l) ξ u hM hp hp1
    hA hB hθ hθ' (hb l hl)).trans_eq ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]

/-- Disjoint blocks contained in a parent list satisfy the required size bound. -/
theorem blocks_card_le {t : Finset β} {blocks : β → Finset ι} {s : Finset ι}
    (hd : (t : Set β).PairwiseDisjoint blocks) (hs : ∀ b ∈ t, blocks b ⊆ s) :
    ∑ b ∈ t, ((blocks b).card:ℝ) ≤ (s.card:ℝ) := by
  have h : t.biUnion blocks ⊆ s := biUnion_subset_iff_forall_subset.mpr hs
  have hc := card_le_card h
  rw [card_biUnion hd] at hc
  exact_mod_cast hc

theorem block_cutoff_le {t : Finset β} {blocks : β → Finset ι} {T : ℝ}
    (hsize : ∑ b ∈ t, ((blocks b).card:ℝ) ≤ T) (M : ℕ) :
    ∑ b ∈ t, (((blocks b).card:ℝ)/M)^2 ≤ (T/M)^2 := by
  calc
    _ ≤ (∑ b ∈ t, ((blocks b).card:ℝ)/M)^2 :=
      sum_sq_le_sq_sum_of_nonneg (fun _ _ => by positivity)
    _ ≤ _ := by
      rw [← sum_div]
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hsize (by positivity)) _

/-- One level in the form of a sum of averages, suitable for feeding
finite maximal inequalities on block decompositions. -/
theorem block_avg_of_size (t : Finset β) (blocks : β → Finset ι)
    (ξ : ι → ℝ) (u : ℝ) {T : ℝ}
    (hM : 0 < M) (hp : 1 / (M:ℝ) ≤ p) (hp1 : p ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hsize : ∑ b ∈ t, ((blocks b).card:ℝ) ≤ T)
    (hb : ∀ m ∈ segmentN M, ∑ h ∈ segmentN m, ∑ b ∈ t,
        ‖∑ i ∈ blocks b, (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖^2 ≤
      A*(m:ℝ) + B*(m:ℝ)^(2-2*θ)) :
    ∑ b ∈ t, avg (fun y => (SelbergArc.count (blocks b) ξ y u p - (blocks b).card*p)^2) ≤
      16 * ((T/M)^2 + (1 + 2*H M)*(A*p + B*p^(2*θ))) := by
  rw [← avg_sum (s := t)
    (F := fun b y => (SelbergArc.count (blocks b) ξ y u p - (blocks b).card*p)^2)
    (fun b _ => ((SelbergArc.count_good (blocks b) ξ u p).sub (good_const _)).sq)]
  refine (block_variance_of_prefix t blocks ξ u hM hp hp1 hA hB hθ hθ' hb).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_left (block_cutoff_le hsize M) _) (by norm_num)

/-- If the blocks have total size at most T at each level, the entire
finite-cutoff contribution is controlled by T and the number of levels. -/
theorem levels_variance_of_size (levels : Finset γ) (t : γ → Finset β)
    (blocks : γ → β → Finset ι) (ξ : ι → ℝ) (u : ℝ) {T : ℝ}
    (hM : 0 < M) (hp : 1 / (M:ℝ) ≤ p) (hp1 : p ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hsize : ∀ l ∈ levels, ∑ b ∈ t l, ((blocks l b).card:ℝ) ≤ T)
    (hb : ∀ l ∈ levels, ∀ m ∈ segmentN M, ∑ h ∈ segmentN m, ∑ b ∈ t l,
        ‖∑ i ∈ blocks l b, (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖^2 ≤
      A*(m:ℝ) + B*(m:ℝ)^(2-2*θ)) :
    (∫ y, ∑ l ∈ levels, ∑ b ∈ t l,
      (SelbergArc.count (blocks l b) ξ y u p - (blocks l b).card*p)^2 ∂law) ≤
      16 * levels.card * ((T/M)^2 + (1 + 2*H M)*(A*p + B*p^(2*θ))) := by
  have hcut := sum_le_sum fun l hl => block_cutoff_le (hsize l hl) M
  rw [sum_const, nsmul_eq_mul] at hcut
  refine (levels_variance_of_prefix levels t blocks ξ u hM hp hp1 hA hB hθ hθ' hb).trans ?_
  rw [mul_assoc (16:ℝ) (levels.card:ℝ), mul_add (levels.card:ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hcut _) (by norm_num)

end BeyondBox.FrequencyWeights
