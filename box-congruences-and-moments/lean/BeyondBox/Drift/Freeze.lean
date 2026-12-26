module

public import BeyondBox.Drift.Cell

/-!
# The drift at the upper grid corner differs by at most two mesh widths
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

theorem coordinate (hJ : 0 < J) (hx : 0 < X) (hu : u ∈ strip 0 X) :
    (u:ℝ)/X ≤ (slot J X u:ℝ)/J ∧ (slot J X u:ℝ)/J ≤ (u:ℝ)/X+1/J ∧
    (slot J X u:ℝ)/J ≤ 1 := by
  have hp := slot_bound hJ hx hu
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  rw [le_div_iff₀ hj]
  constructor
  · exact Nat.le_ceil _
  constructor
  · rw [div_le_iff₀ hj,add_mul,div_mul_cancel₀ _ hj.ne']
    exact (Nat.ceil_lt_add_one (by positivity)).le
  exact (div_le_one hj).mpr (by exact_mod_cast (mem_Icc.mp hp).2)

def frozen (J : ℕ) (T X Y : ℝ) (p : ℕ × ℕ) :=
  height T J J (locate J X Y p).1 (locate J X Y p).2

theorem freeze (hJ : 0 < J) (hx : 0 < X) (hy : 0 < Y) (ht : 0 ≤ T)
    (hp : p ∈ domain 0 X 0 Y) :
    height T X Y p.1 p.2 ≤ frozen J T X Y p ∧
    frozen J T X Y p ≤ height T X Y p.1 p.2 + 2*T/J := by
  obtain ⟨hu,hv⟩ := mem_product.mp hp
  obtain ⟨hi,hi',hi''⟩ := coordinate hJ hx hu
  obtain ⟨hj,hj',_⟩ := coordinate hJ hy hv
  have hh : (p.2:ℝ)/Y ≤ 1 := (div_le_one hy).mpr ((mem_strip le_rfl hy.le).mp hv).2
  simp only [height,frozen,locate]
  refine ⟨by gcongr,?_⟩
  have he := mul_le_mul (sub_le_iff_le_add'.mpr hj') hi''
    (by positivity : 0 ≤ (slot J X p.1:ℝ)/J) (by positivity)
  have hf := mul_le_mul (sub_le_iff_le_add'.mpr hi') hh
    (by positivity : 0 ≤ (p.2:ℝ)/Y) (by positivity)
  have hk := mul_le_mul_of_nonneg_left (add_le_add he hf) ht
  simp only [div_eq_mul_inv] at hk ⊢
  linarith only [hk]

end Drift

end BeyondBox.Pairs
