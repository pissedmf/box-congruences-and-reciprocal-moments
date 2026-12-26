module

public import BeyondBox.Drift.Model

/-!
# The grid cell of a lattice point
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

def slot (J : ℕ) (X : ℝ) (u : ℕ) := ⌈(u:ℝ)/X*J⌉₊
def lo (J : ℕ) (X : ℝ) (i : ℕ) := ((i:ℝ)-1)/J*X
def hi (J : ℕ) (X : ℝ) (i : ℕ) := (i:ℝ)/J*X
def locate (J : ℕ) (X Y : ℝ) (p : ℕ × ℕ) := (slot J X p.1,slot J Y p.2)

theorem slot_bound (hJ : 0 < J) (hx : 0 < X) (hu : u ∈ strip 0 X) :
    slot J X u ∈ segmentN J := by
  obtain ⟨hp,he⟩ := (mem_strip le_rfl hx.le).mp hu
  refine mem_Icc.mpr ⟨Nat.ceil_pos.mpr (by positivity),Nat.ceil_le.mpr ?_⟩
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one hx).mpr he)

theorem locate_mem (hJ : 0 < J) (hx : 0 < X) (hy : 0 < Y) (hp : p ∈ domain 0 X 0 Y) :
    locate J X Y p ∈ mesh J :=
  mem_product.mpr ⟨slot_bound hJ hx (mem_product.mp hp).1,slot_bound hJ hy (mem_product.mp hp).2⟩

theorem edges (hx : 0 < X) (hi' : i ∈ segmentN J) :
    0 ≤ lo J X i ∧ lo J X i ≤ hi J X i ∧ hi J X i ≤ X ∧ hi J X i - lo J X i = X/J := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi'
  have hp : (1:ℝ) ≤ i := by exact_mod_cast hl
  have hq : (i:ℝ) ≤ J := by exact_mod_cast hu
  have hj : (0:ℝ) < J := by linarith
  have hh : hi J X i - lo J X i = X/J := by unfold hi lo; ring
  refine ⟨mul_nonneg (div_nonneg (sub_nonneg.mpr hp) hj.le) hx.le,
    sub_nonneg.mp (by rw [hh]; positivity),?_,hh⟩
  exact mul_le_of_le_one_left hx.le ((div_le_one hj).mpr hq)

theorem in_cell (hx : 0 < X) (hi' : i ∈ segmentN J) :
    u ∈ strip 0 X ∧ slot J X u = i ↔ u ∈ strip (lo J X i) (hi J X i) := by
  obtain ⟨hl,hm,hu,_⟩ := edges hx hi'
  obtain ⟨hp,ht⟩ := mem_Icc.mp hi'
  have hJ : 0 < J := hp.trans ht
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  rw [mem_strip hl (hl.trans hm),mem_strip le_rfl hx.le,slot,Nat.ceil_eq_iff (by omega),
    Nat.cast_sub hp,Nat.cast_one,lo,hi,← div_lt_iff₀ hj,← le_div_iff₀ hj,
    lt_div_iff₀ hx,div_le_iff₀ hx]
  exact ⟨And.right,fun h => ⟨⟨hl.trans_lt h.1,h.2.trans hu⟩,h⟩⟩

end Drift

end BeyondBox.Pairs
