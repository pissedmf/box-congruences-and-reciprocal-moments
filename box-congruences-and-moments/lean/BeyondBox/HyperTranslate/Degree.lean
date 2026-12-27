module

public import BeyondBox.HyperTranslate.Critical
public import BeyondBox.HyperTranslate.Spectral

/-!
# Sparse pairs in a signed inverse-dilate block
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN segment_card)
open Pairs.Targets (progression)
open scoped ComplexConjugate

variable {S : Finset (ℕ × ℕ)} {M : ℕ} {D : ℝ}

def degreeAtMost (M : ℕ) (S : Finset (ℕ × ℕ)) (D : ℝ) : Prop :=
  S ⊆ segmentN M ×ˢ segmentN M ∧
    (∀ r ∈ segmentN M, ((S.filter fun p => p.1 = r).card:ℝ) ≤ D) ∧
    (∀ r ∈ segmentN M, ((S.filter fun p => p.2 = r).card:ℝ) ≤ D)

theorem sum_by_degree (f : ℕ × ℕ → ℕ) (z : ℕ → ℂ)
    (hs : ∀ p ∈ S, f p ∈ segmentN M)
    (h : ∀ r ∈ segmentN M, ((S.filter fun p => f p = r).card:ℝ) ≤ D) :
    (∑ p ∈ S, ‖z (f p)‖^2) ≤ D * ∑ r ∈ segmentN M, ‖z r‖^2 := by
  rw [← sum_fiberwise_of_maps_to hs, mul_sum]
  refine sum_le_sum fun r hr => ?_
  refine (common_bound (B:=‖z r‖^2) ?_).trans
    (mul_le_mul_of_nonneg_right (h r hr) (sq_nonneg _))
  intro p hp
  exact le_of_eq (by rw [(mem_filter.mp hp).2])

theorem signed_degree (h : degreeAtMost M S D) (z : ℕ → ℂ) :
    ‖∑ p ∈ S, z p.1 * conj (z p.2)‖ ≤ D * ∑ r ∈ segmentN M, ‖z r‖^2 := by
  have hx := sum_by_degree Prod.fst z (fun p hp => (mem_product.mp (h.1 hp)).1) h.2.1
  have hy := sum_by_degree Prod.snd z (fun p hp => (mem_product.mp (h.1 hp)).2) h.2.2
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, RCLike.norm_conj]
  have hh : 2 * (∑ p ∈ S, ‖z p.1‖ * ‖z p.2‖) ≤
      (∑ p ∈ S, ‖z p.1‖^2) + (∑ p ∈ S, ‖z p.2‖^2) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun p _ => by linarith [sq_nonneg (‖z p.1‖-‖z p.2‖)]
  linarith only [hx,hy,hh]

theorem degree_symmetric (hs : S ⊆ segmentN M ×ˢ segmentN M)
    (hsym : ∀ p ∈ S, p.swap ∈ S)
    (h : ∀ r ∈ segmentN M, ((S.filter fun p => p.1 = r).card:ℝ) ≤ D) :
    degreeAtMost M S D := by
  refine ⟨hs,h,fun r hr => ?_⟩
  refine le_trans ?_ (h r hr)
  refine Nat.cast_le.mpr (card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn)
  intro p hp
  exact mem_filter.mpr ⟨hsym _ (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩

theorem degree_full (M : ℕ) :
    degreeAtMost M (segmentN M ×ˢ segmentN M) M := by
  refine degree_symmetric (Subset.refl _) (fun p hp => mem_product.mpr (mem_product.mp hp).symm) ?_
  intro r _
  refine Nat.cast_le.mpr (le_trans ?_ (segment_card M).le)
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · exact fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2
  · intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he

theorem degree_diagonal (M : ℕ) :
    degreeAtMost M ((segmentN M ×ˢ segmentN M).filter fun p => p.1 = p.2) 1 := by
  refine degree_symmetric (filter_subset _ _) ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp (mem_filter.mp hp).1).symm,
      (mem_filter.mp hp).2.symm⟩
  intro r _
  apply Nat.cast_le_one.mpr
  refine card_le_one.mpr fun p hp q hq => ?_
  obtain ⟨hp',hp''⟩ := mem_filter.mp hp
  obtain ⟨hq',hq''⟩ := mem_filter.mp hq
  exact Prod.ext (hp''.trans hq''.symm)
    (((mem_filter.mp hp').2.symm.trans hp'').trans (hq''.symm.trans (mem_filter.mp hq').2))

theorem signed_real (hsym : ∀ p ∈ S, p.swap ∈ S) (z : ℕ → ℂ) :
    conj (∑ p ∈ S, z p.1 * conj (z p.2)) = ∑ p ∈ S, z p.1 * conj (z p.2) := by
  rw [map_sum]
  refine sum_nbij' Prod.swap Prod.swap hsym hsym (by simp) (by simp) ?_
  exact fun p _ => by simp [mul_comm]

end BeyondBox.HyperTranslate
