module

public import BeyondBox.Drift.Sum

/-!
# An explicit estimate for the total count on the discrete grid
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

variable (r : Range Z C q) (ha : IsCoprime a (q:ℤ))
    (hx : 0 < X) (hy : 0 < Y) (hJ : 0 < J) (hX : X ≤ C*Z^200) (hY : Y ≤ C*Z^200)
    (hh : Split T L z)
include r ha hx hy hJ hX hY

include hh in
theorem estimate_grid (hu : Supply Z) (hw : 2*T/J ≤ L) (hs : T+L ≤ Z^3) (t : ℝ) :
    |actual a q J T X Y t L - X*Y/q*L| ≤
      budget Z C J + (X+Y)/Z^54 + X*Y/q*g q*(11*z+(2+T)/J) := by
  have he := compare r ha hx hy hJ hX hY hh hu hw hs t
  have hi := model_error r hx hy hJ hh t
  rw [remainder,abs_le] at he
  rw [abs_le] at hi ⊢
  simp only [div_eq_mul_inv] at he hi ⊢
  constructor <;> linarith only [he,hi]

omit r ha hx hy hJ hX hY

structure Fine (Z : ℝ) (J : ℕ) : Prop where
  pos : 0 < J
  lo : Z^10 ≤ (J:ℝ)
  hi : (J:ℝ) ≤ 2*Z^10

theorem ceil_fine (hz : 1 ≤ Z) : Fine Z ⌈Z^10⌉₊ := by
  have hp := zero_lt_one.trans_le hz
  refine ⟨Nat.ceil_pos.mpr (by positivity),Nat.le_ceil _,?_⟩
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Z^10),one_le_pow₀ hz (n:=10)]

theorem budget_le (hz : 1 ≤ Z) (hf : Fine Z J) (C : ℝ) :
    budget Z C J ≤ 64*C^2*Z^193 := by
  have hp := zero_lt_one.trans_le hz
  unfold budget
  calc
    _ ≤ (2*Z^3) * ((2*Z^10)^2*(8*C^2*Z^161)) := by gcongr; exact hf.hi
    _ = 64*C^2*Z^184 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem rare_le (hz : 1 ≤ Z) (hc : 1 ≤ C)
    (h₁ : X ≤ C*Z^200) (h₂ : Y ≤ C*Z^200) :
    (X+Y)/Z^54 ≤ 2*C*Z^193 := by
  have hp := zero_lt_one.trans_le hz
  have ht := zero_lt_one.trans_le hc
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2*C*Z^200 := by linarith
    _ ≤ 2*C*Z^247 := by gcongr; norm_num
    _ = _ := by ring

end Drift

end BeyondBox.Pairs
