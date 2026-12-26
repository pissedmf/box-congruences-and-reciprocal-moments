module

public import BeyondBox.Statistics.Exceptional

/-!
# The selected pairs and the two coordinate marginals
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Sieve PrimeBins ArithmeticFunction
open scoped ContDiff

namespace Size

variable {q δ C : ℝ}

variable {w m u v : ℕ} {W : Finset ℕ}

variable {X Y : ℕ} {s t : Finset ℕ} {p : ℕ × ℕ}

def region (W s t : Finset ℕ) := (s ×ˢ t).filter fun p => p.1 * p.2 ∈ W

def box (W : Finset ℕ) (X Y : ℕ) := region W (segmentN X) (segmentN Y)

def row (W : Finset ℕ) (Y u : ℕ) := (segmentN Y).filter (fun v => u*v ∈ W)

theorem mem_region : p ∈ region W s t ↔ p.1 ∈ s ∧ p.2 ∈ t ∧ p.1*p.2 ∈ W := by
  simp only [region,mem_filter,mem_product,and_assoc]

theorem mem_box : (u,v) ∈ box W X Y ↔
    (1 ≤ u ∧ u ≤ X) ∧ (1 ≤ v ∧ v ≤ Y) ∧ u*v ∈ W := by
  simp only [box,mem_region,segmentN,mem_Icc]

theorem regions (W s t : Finset ℕ) : (region W s t).card = (region W t s).card := by
  refine card_bij (fun p _ => p.swap) ?_ (fun p _ u _ h => Prod.swap_injective h) ?_
  · intro p hp
    obtain ⟨ha,hb,he⟩ := mem_region.mp hp
    exact mem_region.mpr ⟨hb,ha,mul_comm p.1 p.2 ▸ he⟩
  intro p hp
  obtain ⟨ha,hb,he⟩ := mem_region.mp hp
  exact ⟨p.swap,mem_region.mpr ⟨hb,ha,mul_comm p.1 p.2 ▸ he⟩,rfl⟩

theorem by_rows (W s : Finset ℕ) (Y : ℕ) :
    ((region W s (segmentN Y)).card:ℝ) = ∑ u ∈ s, ((row W Y u).card:ℝ) := by
  rw [region,← sum_boole,sum_product]
  simp only [row,sum_boole]

def badRegion (q : ℝ) (W : Finset ℕ) (X : ℕ) :=
  region W (fewBad X q) (segmentN X)

theorem by_product (W : Finset ℕ) (X Y : ℕ) :
    ((box W X Y).card:ℝ) ≤ ∑ w ∈ W, (w.divisors.card:ℝ) := by
  let b := box W X Y
  let f (p : ℕ × ℕ) := p.1*p.2
  have hh : ∀ p ∈ b, f p ∈ W := fun _ h => (mem_region.mp h).2.2
  have he : ∑ _ ∈ b, (1:ℝ) = b.card := by simp
  rw [← sum_fiberwise_of_maps_to hh] at he
  refine he.symm.le.trans ?_
  apply sum_le_sum
  intro w _
  rw [sum_const,nsmul_eq_mul,mul_one,Nat.cast_le]
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨u,v⟩ hp
    obtain ⟨hp,hw⟩ := mem_filter.mp hp
    obtain ⟨hu,hv,_⟩ := mem_box.mp hp
    rw [← hw]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,mul_ne_zero
      (show 0 < u from hu.1).ne' (show 0 < v from hv.1).ne'⟩
  rintro ⟨u,v⟩ hp ⟨u',v'⟩ hp' heq
  change u = u' at heq
  subst u'
  obtain ⟨hp,hw⟩ := mem_filter.mp hp
  have hu := (mem_box.mp hp).1.1
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hu (hw.trans (mem_filter.mp hp').2.symm))

end Size

end BeyondBox.Pairs
