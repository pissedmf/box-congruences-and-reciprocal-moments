module

public import BeyondBox.Statistics.Region

/-!
# Lifting exceptions to selected pairs without an independence assumption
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

theorem reject_subset (W : Finset ℕ) (X : ℕ) (hq : 0 ≤ q) :
    box (W \ kept q W) X X ⊆ (badRegion q W X ∪ region W (segmentN X) (fewBad X q)) ∪
      box (repeatedLow q W) X X := by
  rintro ⟨u,v⟩ h
  obtain ⟨hu,hv,h⟩ := mem_box.mp h
  obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp h
  by_cases ht : Typical q u
  · by_cases ht' : Typical q v
    · have hn₁ : u ≠ 0 := by omega
      have hn₂ : v ≠ 0 := by omega
      have he : ¬ clean q (u*v) := fun hc =>
        hn (mem_filter.mpr ⟨hw,keep_of_typical hq hn₁ hn₂ hc ht ht'⟩)
      have hl : (cardFactors (u*v):ℝ) ≤ 20001*q := by
        rw [cardFactors_mul hn₁ hn₂,Nat.cast_add]
        linarith [ht.total,ht'.total]
      exact mem_union_right _ (mem_box.mpr
        ⟨hu,hv,mem_filter.mpr ⟨mem_filter.mpr ⟨hw,he⟩,hl⟩⟩)
    exact mem_union_left _ (mem_union_right _ (mem_region.mpr
      ⟨mem_Icc.mpr hu,mem_filter.mpr ⟨mem_Icc.mpr hv,ht'⟩,hw⟩))
  exact mem_union_left _ (mem_union_left _ (mem_region.mpr
    ⟨mem_filter.mpr ⟨mem_Icc.mpr hu,ht⟩,mem_Icc.mpr hv,hw⟩))

theorem loss (h : Mertens) (hd : 0 < δ) (hc : 0 ≤ C) :
    ∀ᶠ q : ℝ in atTop, ∀ ⦃W⦄, uniform W q δ C → ∀ X,
      ((box (W \ kept q W) X X).card:ℝ) ≤
        2*(badRegion q W X).card + 2*C*N q * exp (-72*q) := by
  filter_upwards [discarded h hd hc,eventually_ge_atTop (0:ℝ)] with q hh hq
  intro W hw X
  have ha := ((card_le_card (reject_subset W X hq)).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  rw [regions W (segmentN X) (fewBad X q)] at ha
  have he := Nat.cast_le (α := ℝ) |>.mpr ha
  unfold badRegion at he ⊢
  rw [Nat.cast_add,Nat.cast_add,← two_mul] at he
  exact he.trans (add_le_add le_rfl
    ((by_product _ _ _).trans (hh hw)))

end Size

end BeyondBox.Pairs
