module

public import BeyondBox.Drift.Approximation

/-!
# The large-denominator branch follows from the rational rectangle law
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

variable {α s c δ ρ ε N : ℝ} {P : ℕ → Prop} {r : ℚ}

open Limit PrimeBins

def bulk (X β : ℝ) :=
  ∃ r, Window X (1/200) r ∧ |β-(r:ℝ)| * X^3 ≤ exp (-(1/200)*log X)

theorem bulk_law (m : Mertens) (a : Tail.Mean) : Limit.Law bulk := by
  apply Limit.law m a (show (0:ℝ)<1/200 by norm_num) (by norm_num)
  intro ε he
  have ht := tendsto_exp_atBot.comp
    (tendsto_log_atTop.const_mul_atTop_of_neg (show -(1/200:ℝ) < 0 by norm_num))
  filter_upwards [ht.eventually (gt_mem_nhds he)] with X hX
  rintro β ⟨r,hw,hr⟩
  exact ⟨r,hw,hr.trans (le_of_lt hX)⟩

theorem enter_bulk (hz : 1 ≤ Z)
    (hl : Z^202 ≤ r.den) (hu : (r.den:ℝ) ≤ Z^399)
    (hr : |α*r.den-r.num| ≤ 1/Z^399) : bulk (Z^200) α := by
  have hp := zero_lt_one.trans_le hz
  have ht : exp (1/200*log (Z^200)) = Z := by
    rw [log_pow,← mul_assoc]
    norm_num
    exact exp_log hp
  refine ⟨r,⟨?_,?_⟩,?_⟩
  · rw [ht,← pow_succ]
    exact (pow_le_pow_right₀ hz (by decide : 200+1 ≤ (202:ℕ))).trans hl
  · rw [ht,← pow_mul]
    exact (mul_le_mul_of_nonneg_right hu hp.le).trans_eq (pow_succ Z 399).symm
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  rw [neg_mul,exp_neg,ht,Rat.cast_def,sub_div' hd.ne',abs_div,abs_of_pos hd]
  calc
    _ ≤ 1/Z^399/Z^202*(Z^200)^3 := by gcongr
    _ = Z⁻¹ := by field_simp

end Drift

end BeyondBox.Pairs
