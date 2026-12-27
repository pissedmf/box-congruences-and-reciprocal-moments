module

public import BeyondBox.SiftTuples.Relative
public import BeyondBox.SiftTuples.Affine

/-!
# Forbidding all but a bounded number of bands on each list
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open scoped Function

variable {ρ J : Type*} [Fintype ρ]

def forbidden (B : J → Finset ℕ) (L : ρ → Finset J) (T : Finset J) :=
  (univ.biUnion L \ T).biUnion B

def emptyBand (B : J → Finset ℕ) (j : J) (n : ℕ) : Prop :=
  ∀ p ∈ B j, ¬p ∣ n

theorem failing_cover (B : J → Finset ℕ) (L : ρ → Finset J) (K n : ℕ)
    (h : ∀ r, ((L r).filter fun j => ¬emptyBand B j n).card < K) :
    ∃ T ∈ patterns L K, ∀ p ∈ forbidden B L T, ¬p ∣ n := by
  let T := occupied (univ.biUnion L) (emptyBand B) n
  have he (r : ρ) : T ∩ L r = (L r).filter fun j => ¬emptyBand B j n := by
    ext j
    simp only [T, occupied, mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,
      fun h => ⟨⟨mem_biUnion.mpr ⟨r, mem_univ _, h.1⟩,h.2⟩,h.1⟩⟩
  refine ⟨T, patterns_mem.mpr ⟨filter_subset _ _, fun r => by rw [he]; exact h r⟩, ?_⟩
  intro p hp hd
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hj₀,hj₁⟩ := mem_sdiff.mp hj
  exact hj₁ (mem_filter.mpr ⟨hj₀,fun h => h p hp hd⟩)

theorem pattern_size {L : ρ → Finset J} {K : ℕ} {T : Finset J} (h : T ∈ patterns L K) :
    T.card ≤ Fintype.card ρ * (K - 1) := by
  obtain ⟨hs, he⟩ := patterns_mem.mp h
  have ht : T ⊆ univ.biUnion (fun r => T ∩ L r) := by
    intro j hj
    obtain ⟨r,hr,hj'⟩ := mem_biUnion.mp (hs hj)
    exact mem_biUnion.mpr ⟨r,hr,mem_inter.mpr ⟨hj,hj'⟩⟩
  calc
    _ ≤ _ := card_le_card ht
    _ ≤ ∑ r, (T ∩ L r).card := card_biUnion_le
    _ ≤ ∑ _r : ρ, (K - 1) := sum_le_sum fun r _ => Nat.le_pred_of_lt (he r)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

theorem forbidden_cost (B : J → Finset ℕ) (L : ρ → Finset J) (K : ℕ)
    (hb : Pairwise (Disjoint on B)) (e : J → ℝ)
    (he : ∀ j ∈ univ.biUnion L, |2 * density (B j) - 1| ≤ e j)
    (hs : ∑ j ∈ univ.biUnion L, e j ≤ 1/2) {T : Finset J} (ht : T ∈ patterns L K) :
    density (forbidden B L T) ≤
      (2:ℝ) ^ (Fintype.card ρ * (K-1) + 1) * (1/2:ℝ) ^ (univ.biUnion L).card := by
  let A := univ.biUnion L
  have hn : ∀ j ∈ A, 0 ≤ e j := fun j hj => (abs_nonneg _).trans (he j hj)
  have hu : ∑ j ∈ A \ T, e j ≤ 1/2 :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i h _ => hn i h)).trans hs
  have h := relative_product (A \ T) (fun j => density (B j)) (fun _ => 1/2) e
    (fun _ _ => by norm_num) (fun i hi => hn i (mem_sdiff.mp hi).1)
    (fun i hi => by
      rw [abs_le]
      have hx := abs_le.mp (he i (mem_sdiff.mp hi).1)
      constructor <;> linarith) hu
  rw [prod_const] at h
  have hD : density (forbidden B L T) = ∏ j ∈ A \ T, density (B j) :=
    prod_biUnion (fun _ _ _ _ h => hb h)
  have hc := card_sdiff_add_card_eq_card (patterns_mem.mp ht).1
  have hz : ((1/2:ℝ) ^ (A \ T).card) = 2 ^ T.card * ((1/2:ℝ) ^ A.card) := by
    conv_rhs => rw [← hc, pow_add]
    rw [mul_left_comm, ← mul_pow]
    norm_num [A]
  rw [hD]
  refine le_trans (b := 2 * ((1/2:ℝ) ^ (A \ T).card)) ?_ ?_
  · have hp : 0 ≤ (1/2:ℝ) ^ (A \ T).card := by positivity
    linarith [(abs_le.mp h).2, mul_le_mul_of_nonneg_right hu hp]
  · rw [hz, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (pattern_size ht))
      (by positivity)) (by norm_num)

theorem all_forbidden_cost (B : J → Finset ℕ) (L : ρ → Finset J) (K : ℕ)
    (hb : Pairwise (Disjoint on B)) (hd : Pairwise (Disjoint on L)) (e : J → ℝ)
    (he : ∀ j ∈ univ.biUnion L, |2 * density (B j) - 1| ≤ e j)
    (hs : ∑ j ∈ univ.biUnion L, e j ≤ 1/2) :
    (∑ T ∈ patterns L K, density (forbidden B L T)) ≤
      (2:ℝ) ^ (Fintype.card ρ * (K-1) + 1) * ∏ r, listShare K (L r).card := by
  refine (sum_le_sum fun _ h => forbidden_cost B L K hb e he hs h).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, ← fair_patterns L K hd, mul_left_comm]

end BeyondBox.SiftTuples
