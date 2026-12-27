module

public import BeyondBox.BilliardTable.Count

/-!
# Transferring coprime harmonic mass to the multiplication table
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

def blocks (i : ℕ) (A : Finset ℕ) (D : ℕ → Finset ℕ) :=
  A.biUnion fun a => pieces i a (D a) ∅

def pairMass (A : Finset ℕ) : ℝ :=
  ∑ t ∈ goodPairs A, (t.1 : ℝ)⁻¹ * (t.2 : ℝ)⁻¹

variable {i : ℕ} {z L : ℝ} {A : Finset ℕ} {D : ℕ → Finset ℕ}

theorem pair_lower (mt : Mertens) (hs : Scale i z) (hL : 0 ≤ L)
    (ha : ∀ a ∈ A, Small i z a) (hD : ∀ a ∈ A, Selection a (D a))
    (hd : ∀ a ∈ A, L ≤ (D a).card) :
    price i L ^ 2 * pairMass A ≤ ((goodPairs (blocks i A D)).card : ℝ) := by
  let R (a : ℕ) := pieces i a (D a) ∅
  let G (t : ℕ × ℕ) := (R t.1 ×ˢ R t.2).filter fun u => u.1.Coprime u.2
  have hmem {t : ℕ × ℕ} (ht : t ∈ goodPairs A) : t.1 ∈ A ∧ t.2 ∈ A :=
    mem_product.mp (mem_filter.mp ht).1
  have hmem' {t u : ℕ × ℕ} (hu : u ∈ G t) : u.1 ∈ R t.1 ∧ u.2 ∈ R t.2 :=
    mem_product.mp (mem_filter.mp hu).1
  have hdis : (↑(goodPairs A) : Set (ℕ × ℕ)).PairwiseDisjoint G := by
    intro t ht s hu hn
    apply Finset.disjoint_left.mpr
    intro x hxt hxs
    exact hn (Prod.ext
      (pieces_unique (ha _ (hmem ht).1) (ha _ (hmem hu).1) hs
        (hD _ (hmem ht).1) (hD _ (hmem hu).1) (hmem' hxt).1 (hmem' hxs).1)
      (pieces_unique (ha _ (hmem ht).2) (ha _ (hmem hu).2) hs
        (hD _ (hmem ht).2) (hD _ (hmem hu).2) (hmem' hxt).2 (hmem' hxs).2))
  have hsub : (goodPairs A).biUnion G ⊆ goodPairs (blocks i A D) := by
    intro x hx
    obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨
      mem_biUnion.mpr ⟨_, (hmem ht).1, (hmem' hxt).1⟩,
      mem_biUnion.mpr ⟨_, (hmem ht).2, (hmem' hxt).2⟩⟩, (mem_filter.mp hxt).2⟩
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hsub))
  rw [card_biUnion hdis, Nat.cast_sum, pairMass, mul_sum]
  refine sum_le_sum fun t ht => ?_
  let S (n : ℕ) := (R t.2).filter fun m => n.Coprime m
  have hc : ((R t.1).sigma S).card ≤ (G t).card := by
    apply card_le_card_of_injOn (fun x => (x.1, x.2))
    · rintro ⟨n,m⟩ h
      obtain ⟨hn, hm⟩ := mem_sigma.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hn, (mem_filter.mp hm).1⟩, (mem_filter.mp hm).2⟩
    · rintro ⟨n,m⟩ _ ⟨n',m'⟩ _ h
      simpa using h
  refine le_trans ?_ (Nat.cast_le.mpr hc)
  rw [card_sigma, Nat.cast_sum]
  obtain ⟨ha₁,ha₂⟩ := hmem ht
  have h₁ : price i L * (t.1 : ℝ)⁻¹ ≤ (R t.1).card :=
    pieces_lower mt (ha _ ha₁) hs (hD _ ha₁) (hd _ ha₁) (by simp)
  have h₂ (n : ℕ) (hn : n ∈ R t.1) : price i L * (t.2 : ℝ)⁻¹ ≤ (S n).card := by
    obtain ⟨F,hF,hc⟩ := pieces_away (ha _ ha₁) (ha _ ha₂) hs (hD _ ha₁) (hD _ ha₂)
      (mem_filter.mp ht).2 hn
    refine (pieces_lower mt (ha _ ha₂) hs (hD _ ha₂) (hd _ ha₂) hF).trans ?_
    exact Nat.cast_le.mpr (card_le_card (fun m hm =>
      mem_filter.mpr ⟨pieces_mono _ _ _ _ hm, hc m hm⟩))
  refine le_trans ?_ (sum_le_sum h₂)
  rw [sum_const, nsmul_eq_mul]
  have hh := price_nonneg i hL
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (by positivity))
  exact le_of_eq (by ring)

end BeyondBox.BilliardTable
