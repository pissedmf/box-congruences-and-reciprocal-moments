module

public import BeyondBox.SquareSieve.Retained

/-!
# Summing the prescribed squares and removing a power-saving tail
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.SquareSieve

abbrev Quad := ℕ × Triple

/-- The first coordinate records the prescribed square. -/
def pack (Q : Finset ℕ) (s : ℕ → Finset Triple) : Finset Quad :=
  Q.biUnion fun q => {q} ×ˢ s q

theorem mem_pack {Q : Finset ℕ} {s : ℕ → Finset Triple} {x : Quad} :
    x ∈ pack Q s ↔ x.1 ∈ Q ∧ x.2 ∈ s x.1 := by
  simp only [pack,mem_biUnion,mem_product,mem_singleton]
  exact ⟨by rintro ⟨q,hq,he,hs⟩; rw [he]; exact ⟨hq,hs⟩,fun h => ⟨_,h.1,rfl,h.2⟩⟩

theorem pack_card (Q : Finset ℕ) (s : ℕ → Finset Triple) :
    (pack Q s).card = ∑ q ∈ Q, (s q).card := by
  unfold pack
  have h : (↑Q : Set ℕ).PairwiseDisjoint fun q => ({q} ×ˢ s q) := by
    intro q _ r _ hne
    exact disjoint_left.mpr fun _ hx hy => hne
      ((mem_singleton.mp (mem_product.mp hx).1).symm.trans (mem_singleton.mp (mem_product.mp hy).1))
  rw [card_biUnion h]
  simp only [card_product, card_singleton, one_mul]

theorem packed_count {H κ c : ℝ} {M : ℕ} (hH : 1 < H) (hc : 0 < c)
    (Q : Finset ℕ) (s : ℕ → Finset Triple)
    (hq : ∀ q ∈ Q, Qrange H κ q)
    (hsize : H ^ κ / (64 ^ 3 * Real.log H ^ 3) ≤ Q.card)
    (hrow : ∀ q ∈ Q, mass c H q M / 4 ≤ (s q).card) :
    (c / (4 * 64 ^ 4 * (M : ℝ) ^ 3)) * H ^ (5 - κ) / Real.log H ^ 3 ≤
      (pack Q s).card := by
  have hh : 0 < H := by linarith
  have hlog := Real.log_pos hH
  let b := c * H ^ 5 / ((8 * H ^ κ) ^ 2 * (M : ℝ) ^ 3) / 4
  have hlow (q : ℕ) (h : q ∈ Q) : b ≤ (s q).card := by
    obtain ⟨hq₁, hq₂⟩ := (hq q h).bounds hh
    have hpos := (Real.rpow_pos_of_pos hh κ).trans_le hq₁
    refine le_trans ?_ (hrow q h)
    by_cases hM : M = 0
    · simp [b, mass, hM]
    · unfold b mass
      gcongr
  rw [pack_card, Nat.cast_sum]
  calc
    _ = H ^ κ / (64 ^ 3 * Real.log H ^ 3) * b := by
      have hp := Real.rpow_pos_of_pos hh κ
      rw [Real.rpow_sub hh, Real.rpow_ofNat]
      unfold b
      by_cases hM : M = 0
      · simp [hM]
      · field_simp
        ring
    _ ≤ (Q.card : ℝ) * b := mul_le_mul_of_nonneg_right hsize (by unfold b; positivity)
    _ = ∑ _ ∈ Q, b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hlow

/-- Power savings beat the logarithmic losses from the three prime intervals. -/
theorem remove_tail {κ A : ℝ} (hA : 0 < A) (U B : ℝ → Finset Quad)
    (hU : ∀ᶠ H : ℝ in atTop,
      A * H ^ (5 - κ) / Real.log H ^ 3 ≤ (U H).card)
    (hB : ∃ η : ℝ, 0 < η ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℝ in atTop,
      ((B H).card : ℝ) ≤ K * H ^ (5 - κ - η)) :
    ∀ᶠ H : ℝ in atTop,
      A / 2 * H ^ (5 - κ) / Real.log H ^ 3 ≤ (U H \ B H).card := by
  obtain ⟨η, hη, K, hK, hB⟩ := hB
  filter_upwards [hU, hB, tail_negligible hη (show 0 < A / 2 by positivity)
    hK (5 - κ)] with H h1 h2 h3
  have hsub : U H ⊆ (U H \ B H) ∪ B H := by
    intro z hz
    by_cases h : z ∈ B H
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz, h⟩)
  have hcard : ((U H).card : ℝ) ≤ ((U H \ B H).card : ℝ) + (B H).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  rw [show A * H ^ (5 - κ) / Real.log H ^ 3 =
    2 * (A / 2 * H ^ (5 - κ) / Real.log H ^ 3) by ring] at h1
  linarith

end BeyondBox.SquareSieve
