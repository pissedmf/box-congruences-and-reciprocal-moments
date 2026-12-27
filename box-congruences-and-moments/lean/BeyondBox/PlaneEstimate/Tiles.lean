module

public import BeyondBox.PlaneEstimate.Base
public import BeyondBox.Geometry.Converse

/-!
# Uniformly shortening each digit side
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.PlaneEstimate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cut (h : Widths ι) (q : ℕ) (hq : 0 < q) : Widths ι where
  side i := h.side i ⌈/⌉ q
  pos i := by
    by_contra! hn
    have hh := (ceilDiv_le_iff_le_mul hq).mp hn
    rw [mul_zero] at hh
    exact (h.pos i).not_ge hh

omit [Fintype ι] [DecidableEq ι] in
theorem cut_bounds (h : Widths ι) {q : ℕ} (hq : 0 < q) (i : ι) :
    let g := cut h q hq
    q*(g.side i - 1) < h.side i ∧ h.side i ≤ g.side i * q ∧ g.side i ≤ h.side i := by
  intro g
  have hh : h.side i ≤ q * g.side i :=
    (ceilDiv_le_iff_le_mul hq).mp le_rfl
  refine ⟨?_,by rwa [mul_comm],(ceilDiv_le_iff_le_mul hq).mpr
    (le_mul_of_one_le_left (Nat.zero_le _) hq)⟩
  by_contra! he
  have hu : g.side i ≤ g.side i - 1 := (ceilDiv_le_iff_le_mul hq).mpr he
  have hi := g.pos i
  omega

theorem cut_cover (h : Widths ι) {q : ℕ} (hq : 0 < q) :
    ∃ C, Covers h.grid (cut h q hq).grid C ∧ C.card ≤ q ^ Fintype.card ι := by
  let g := cut h q hq
  refine ⟨(Tiles.index h.side g.side).image (offset g),?_,card_image_le.trans ?_⟩
  · intro x hx
    obtain ⟨u,hu,_⟩ := BeyondBox.partition x hx g
    exact ⟨_,mem_image_of_mem _ u.property,hu⟩
  rw [Tiles.index,card_box,← card_univ,← prod_const]
  exact prod_le_prod fun i _ => by
    rw [card_range]
    exact (ceilDiv_le_iff_le_mul (g.pos i)).mpr (cut_bounds h hq i).2.1

theorem grid_size (h : Widths ι) : h.grid.card = ∏ i, h.side i := by
  rw [Widths.grid,card_box]
  exact prod_congr rfl fun i _ => by simp

/-- Unless the shortened grid consists of one point, one coordinate
alone saves at least q/2 in volume. -/
theorem cut_size (h : Widths ι) {q : ℕ} (hq : 0 < q) :
    (cut h q hq).grid.card = 1 ∨ q * (cut h q hq).grid.card ≤ 2 * h.grid.card := by
  let g := cut h q hq
  rw [grid_size,grid_size]
  by_cases hs : ∀ i, g.side i = 1
  · left
    exact prod_eq_one fun i _ => hs i
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  right
  have hb := (cut_bounds h hq i).1
  have h₁ : 2 ≤ g.side i := by have := g.pos i; omega
  have hh : q * g.side i ≤ 2*h.side i := by
    have hm := Nat.mul_le_mul_left q (show g.side i ≤ 2*(g.side i-1) by omega)
    rw [mul_left_comm] at hm
    exact hm.trans (Nat.mul_le_mul_left _ hb.le)
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ h.side (mem_univ i),
    ← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul hh (prod_le_prod fun j _ => (cut_bounds h hq j).2.2)

end BeyondBox.PlaneEstimate
