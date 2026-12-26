module

public import BeyondBox.Targets.Partition

/-!
# Squeezing continuously varying aspect ratios on a fixed finite grid
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Thin
open scoped Topology

namespace Targets

variable {a z : ℤ} {q h i j k d m n u v : ℕ} {x y A B C X ε ρ η θ δ H : ℝ} {r : ℚ}

open BeyondBox.Pairs.Dilation PrimeBins

private theorem mono {b c u : ℝ} (hx : 0 < X) (hh : 1 ≤ H) (hab : A ≤ B) (r : ℚ) :
    ((tile r u c X A b).card:ℝ) / (X/H) ≤ ((tile r u c X B b).card:ℝ) / (X/H) := by
  have hp : 0 < H := by linarith
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  rintro ⟨i,j⟩ hs
  obtain ⟨⟨hi,hi'⟩,ht⟩ := mem_tile.mp hs
  exact mem_tile.mpr ⟨⟨hi,hi'.trans (Nat.floor_mono (by gcongr))⟩,ht⟩

theorem uniform (mt : Mertens) (a : Tail.Mean) (s : Shiu)
    (hδ : 0 < δ) (hu : δ ≤ 1/2) (hp : 0 < ρ) (hA : 0 < A) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ H, Range ρ X H → ∀ B u : ℝ,
      A ≤ B → B ≤ C → |((tile r u (1/H) X B 1).card:ℝ)/(X/H)-B| < ε := by
  let e := ε/3
  have hd : 0 < e := div_pos he (by norm_num : (0:ℝ) < 3)
  let S := range (⌊C/e⌋₊+2)
  have h : ∀ᶠ X : ℝ in atTop, ∀ i ∈ S, ∀ r, Window X δ r → ∀ H, Range ρ X H → ∀ u,
      |((tile r u (1/H) X (A+i*e) 1).card:ℝ)/(X/H)-(A+i*e)| < e := by
    apply eventually_all_finset S |>.mpr
    intro i _
    simpa only [one_mul,mul_one] using Thin.rational mt a s hδ hu hp zero_lt_one
      (by unfold e; positivity : 0 < A+i*e) zero_lt_one hd
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with X hs hx r hr H hh B u hb hc
  let i := ⌊(B-A)/e⌋₊
  have hi : i ≤ ⌊C/e⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le)
  have hl : A+i*e ≤ B := by
    have ht : (i:ℝ) ≤ (B-A)/e := Nat.floor_le (div_nonneg (sub_nonneg.mpr hb) hd.le)
    linarith [(le_div_iff₀ hd).mp ht]
  have ht : B ≤ A+(↑(i+1:ℕ):ℝ)*e := by
    have h₁ : (B-A)/e < (i:ℝ)+1 := Nat.lt_floor_add_one _
    rw [Nat.cast_add,Nat.cast_one]
    linarith [(div_lt_iff₀ hd).mp h₁]
  have h₁ := (abs_lt.mp (hs i (mem_range.mpr (by omega)) r hr H hh u)).1
  have h₂ := (abs_lt.mp (hs (i+1) (mem_range.mpr (by omega)) r hr H hh u)).2
  have h₃ := mono (u:=u) (b:=1) (c:=1/H) hx hh.1 hl r
  have h₄ := mono (u:=u) (b:=1) (c:=1/H) hx hh.1 ht r
  rw [Nat.cast_add,Nat.cast_one] at h₂ ht h₄
  have : ε = 3*e := by unfold e; ring
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end Targets

end BeyondBox.Pairs
