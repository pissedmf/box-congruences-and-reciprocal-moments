module

public import BeyondBox.Drift.Freeze

/-!
# Summing exactly over the selected grid cells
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

variable {p w : ℕ × ℕ}

def chosen (a h : ℤ) (q J : ℕ) (T X Y t L : ℝ) :=
  (Hyperbola.box a h q 0 X 0 Y).filter (fun p => lit J T t L h (locate J X Y p))

def tile (a h : ℤ) (q J : ℕ) (X Y : ℝ) (w : ℕ × ℕ) :=
  Hyperbola.box a h q (lo J X w.1) (hi J X w.1) (lo J Y w.2) (hi J Y w.2)

theorem fibre (hx : 0 < X) (hy : 0 < Y) (hw : w ∈ samples J T t L h)
    (a : ℤ) (q : ℕ) :
    (chosen a h q J T X Y t L).filter (fun p => locate J X Y p = w) =
      tile a h q J X Y w := by
  rcases w with ⟨i,j⟩
  obtain ⟨hw,hl⟩ := mem_filter.mp hw
  obtain ⟨hi,hj⟩ := mem_product.mp hw
  ext ⟨u,v⟩
  rw [mem_filter,chosen,mem_filter]
  simp only [tile,Hyperbola.mem_box,locate,Prod.mk.injEq,
    ← in_cell hx hi,← in_cell hy hj]
  constructor
  · rintro ⟨⟨⟨hu,hv,hg⟩,_⟩,he,hf⟩
    exact ⟨⟨hu,he⟩,⟨hv,hf⟩,hg⟩
  rintro ⟨⟨hu,he⟩,⟨hv,hf⟩,hg⟩
  exact ⟨⟨⟨hu,hv,hg⟩,by rw [he,hf]; exact hl⟩,he,hf⟩

theorem subdivide (hx : 0 < X) (hy : 0 < Y) (hJ : 0 < J)
    (a h : ℤ) (q : ℕ) (T t L : ℝ) :
    ((chosen a h q J T X Y t L).card:ℝ) =
      ∑ w ∈ samples J T t L h, ((tile a h q J X Y w).card:ℝ) := by
  have hm : Set.MapsTo (locate J X Y) (chosen a h q J T X Y t L)
      (samples J T t L h) := by
    intro p hp
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨locate_mem hJ hx hy (mem_filter.mp hp).1,hl⟩
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  exact sum_congr rfl fun w hw => by rw [fibre hx hy hw]

def estimate (q J : ℕ) (T X Y t L : ℝ) (h : ℤ) :=
  X*Y/q/(J:ℝ)^2 * (G q h * (samples J T t L h).card)

def observed (a : ℤ) (q J : ℕ) (T X Y t L : ℝ) (h : ℤ) : ℝ :=
  (chosen a h q J T X Y t L).card

theorem samples_bound (J : ℕ) (T t L : ℝ) (h : ℤ) :
    ((samples J T t L h).card:ℝ) ≤ (J:ℝ)^2 := by
  have hi : (samples J T t L h).card ≤ (mesh J).card := card_filter_le _ _
  rw [mesh,card_product,segment_card,← sq] at hi
  exact_mod_cast hi

end Drift

end BeyondBox.Pairs
