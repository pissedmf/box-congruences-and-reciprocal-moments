module

public import BeyondBox.Drift.Rows

/-!
# Both orientations of the exceptional contribution
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Arc Endpoint Hyperbola
open Size hiding row
open scoped Topology

namespace Drift

variable {a h k : ℤ} {q d i j m n u v J : ℕ}
  {A B C L T X Y Z t z x y : ℝ}

def side (a h : ℤ) (q : ℕ) (Z T X Y t L : ℝ) :=
  ((largeRows q Z X) ×ˢ (segmentN ⌊Y⌋₊)).filter
    (fun p => congr a h q p ∧ band T X Y t L p.1 p.2)

theorem side_bound (r : Range Z C q) (ha : IsCoprime a (q:ℤ)) (hh : Split T L z)
    (hx : 0 < X) (hy : 0 < Y) (h : ℤ) (t : ℝ) :
    ((side a h q Z T X Y t L).card:ℝ) ≤ X/Z^54 + 3*Y*z*(X/q*g q) := by
  rw [side,← sum_boole,sum_product]
  simp only [sum_boole]
  exact oriented r ha hh hx hy h t

theorem exceptional (r : Range Z C q) (ha : IsCoprime a (q:ℤ))
    (he : Z^110 < (common h q:ℝ)) (hh : Split T L z)
    (hx : 0 < X) (hy : 0 < Y) (t : ℝ) {s : Finset (ℕ × ℕ)}
    (hs : s ⊆ Hyperbola.box a h q 0 X 0 Y)
    (hb : ∀ p ∈ s, band T X Y t L p.1 p.2) :
    (s.card:ℝ) ≤ (X+Y)/Z^54 + X*Y/q*g q*(6*z) := by
  let R := side a h q Z T X Y t L
  let S := side a h q Z T Y X t L
  have hv : s ⊆ R ∪ S.image Prod.swap := by
    rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv,hg⟩ := Hyperbola.mem_box.mp (hs hp)
    rw [strip_zero] at hu hv
    have hj := hb (u,v) hp
    rcases heavy r.pos ha he hg with hl|hl
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hu,hl⟩,hv⟩,hg,hj⟩)
    have hf : congr a h q (v,u) := by
      unfold Hyperbola.congr
      dsimp
      rw [mul_right_comm]
      exact hg
    exact mem_union_right _ (mem_image.mpr ⟨(v,u),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hv,hl⟩,hu⟩,hf,(Drift.flip T X Y t L u v).mp hj⟩,rfl⟩)
  have hi : s.card ≤ R.card+S.card :=
    (card_le_card hv).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hi' := Nat.cast_le (α:=ℝ) |>.mpr hi
  rw [Nat.cast_add] at hi'
  exact hi'.trans ((add_le_add (side_bound r ha hh hx hy h t)
    (side_bound r ha hh hy hx h t)).trans_eq (by ring))

end Drift

end BeyondBox.Pairs
