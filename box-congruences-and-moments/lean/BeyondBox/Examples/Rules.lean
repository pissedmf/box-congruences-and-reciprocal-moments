module

public import BeyondBox.Examples.Powers

/-!
# Two choices of the next partial quotient
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

open Hyperbola

namespace Examples

variable {f : ℕ → ℚ} {β : ℝ}

variable {F : Rule}

theorem even_bound (hn : n%2 = 0) : Q (sequence alternating) (n+1) ≤
    (7*2^n)*Q (sequence alternating) n := by
  have he : (alternating n (prev alternating n) (sequence alternating n).den:ℝ)
      ≤ 2^(n+1) := by
    change ((if n%2 = 0 then _ else _ : ℕ):ℝ) ≤ _
    rw [ite_eq_left hn]
    exact_mod_cast (align_bound _ _ _).le
  rw [step_formula]
  have hf : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  rw [pow_succ] at he
  have hp := (qpos (sequence alternating) n).le
  linarith only [prev_le alternating n,mul_le_mul_of_nonneg_right hf hp,
    mul_le_mul_of_nonneg_right he hp]

theorem alternating_slow : Slow (sequence alternating) := by
  intro K hk
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [accepted alternating hk,ht.eventually (eventually_gt_atTop (K*7))] with n h h'
  by_cases hn : n%2 = 0
  · have hp := qpos (sequence alternating) n
    refine (mul_le_mul_of_nonneg_left (even_bound hn) hk.le).trans_lt ?_
    rw [← mul_assoc,← mul_assoc,sq]
    apply mul_lt_mul_of_pos_right _ hp
    have hi : K*7 < (2:ℝ)^n := h'
    refine (mul_lt_mul_of_pos_right hi (by positivity : (0:ℝ) < 2^n)).trans_le ?_
    rw [← mul_pow,show (2:ℝ)*2=4 by norm_num]
    exact (chain _).lower _
  have hi := h 1 one_pos (one_le_pow₀ (gone (sequence _ _).den_pos)) (jump_odd hn)
  rwa [Accept,mul_one] at hi

def gentle : Rule := fun n _ q => ⌊(q:ℝ)/(((n:ℝ)+1)*g q^3)⌋₊

theorem gentle_jump (n : ℕ) :
    Jump gentle n (((n:ℝ)+1)*g (sequence gentle n).den^3) := rfl

theorem gentle_jumps : Jumps (sequence gentle) := by
  refine jumps (Frequently.of_forall fun n => ⟨_,?_,le_rfl,gentle_jump n⟩)
  exact pow_pos (zero_lt_one.trans_le (gone (sequence gentle n).den_pos)) 3

theorem gentle_quiet : Quiet (sequence gentle) := by
  intro K hk
  filter_upwards [accepted gentle hk] with n h
  exact h _ (pow_pos (zero_lt_one.trans_le (gone (sequence gentle n).den_pos)) 3)
    le_rfl (gentle_jump n)

end Examples

end Endpoint

end BeyondBox.Pairs
