module

public import BeyondBox.Arc.Compare

/-!
# At most three units of discrepancy per complete period
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Arc

variable {r : ℚ} {d i j : ℕ} {a z t : ℤ}

variable {α u l : ℝ}

theorem large_grid (h : close α r) (u l : ℝ) :
    (hits α u l r.den).card ≤
      (integers (r.den*u-1) (r.den*(u+l)+1)).card := by
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have he (i) (hi : i ∈ hits α u l r.den) : ∃ z : ℤ, α*i-z ∈ Set.Ico u (u+l) :=
    (mem_filter.mp hi).2
  choose! z hz using he
  apply card_le_card_of_injOn (fun i => grid r i (z i))
  · intro i hi
    have ht := drift h (mem_filter.mp hi).1 (z i)
    obtain ⟨hl,hu⟩ := hz i hi
    apply mem_integers.mpr
    constructor
    · linarith [(abs_le.mp ht).2,mul_le_mul_of_nonneg_left hl hd.le]
    linarith [(abs_le.mp ht).1,mul_lt_mul_of_pos_left hu hd]
  exact fun i hi j hj => inject (mem_filter.mp hi).1 (mem_filter.mp hj).1

theorem small_grid (h : close α r) (hl : l ≤ 1) (u : ℝ) :
    (integers (r.den*u+1) (r.den*(u+l)-1)).card ≤ (hits α u l r.den).card := by
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  choose i hi z hz using onto r
  let s := integers (r.den*u+1) (r.den*(u+l)-1)
  have he (k) (hk : k ∈ s) : α * i k - z k ∈ Set.Ico u (u+l) := by
    have ht := drift h (hi k) (z k)
    rw [hz] at ht
    obtain ⟨ha,hb⟩ := mem_integers.mp hk
    constructor
    · apply le_of_mul_le_mul_left _ hd
      linarith [(abs_le.mp ht).1]
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith [(abs_le.mp ht).2]
  apply card_le_card_of_injOn i
  · exact fun k hk => mem_filter.mpr ⟨hi k,z k,he k hk⟩
  intro k hk t ht hit
  have he' := he t ht
  rw [← hit] at he'
  have hu := unique hl (he k hk) he'
  calc
    k = grid r (i k) (z k) := (hz k).symm
    _ = grid r (i t) (z t) := by rw [hit,hu]
    _ = t := hz t

theorem block (h : close α r) (h₀ : 0 ≤ l) (h₁ : l ≤ 1) (u : ℝ) :
    |count α u l r.den - r.den*l| ≤ 3 := by
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hu := (Nat.cast_le (α := ℝ) |>.mpr (large_grid h u l)).trans
    (upper_count (by nlinarith))
  have hl := (lower_count _ _).trans (Nat.cast_le (α := ℝ) |>.mpr (small_grid h h₁ u))
  unfold count
  rw [abs_le]
  constructor <;> linarith

end Arc

end BeyondBox.Pairs
