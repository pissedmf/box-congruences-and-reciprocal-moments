module

public import BeyondBox.DivisorTransfer.Discrepancy

/-!
# Transfer from the centered translation moment to the divisor problem
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

/-- The translated-divisor conclusion, with one constant for all N,
all moduli 2 ≤ q ≤ N, and all reduced classes. -/
def Conclusion (r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (N q : ℕ) [NeZero q], 1 < q → q ≤ N → ∀ a : ZMod q, IsUnit a →
      |discrepancy a N| ≤ C*(N:ℝ)^ε*(q:ℝ)^(1/(2*(r:ℝ)+2))*√((N:ℝ)/q)

/-- First part of the argument uses only the two-variable box conclusion. -/
theorem transfer (hr : 0 < r) (hb : BH) (hm : MomentInput r) : Conclusion r := by
  obtain ⟨F,hf,hb⟩ := hb
  obtain ⟨L,hl,hm⟩ := hm
  intro ε hε
  have h := ((Subpower.const (by norm_num : (1:ℝ) ≤ 16)).mul
    (loss_subpower hf hl).envelope).mul (subpower_log.pow 2)
  obtain ⟨C,hC,hc⟩ := h.2 ε hε
  refine ⟨C,hC,?_⟩
  intro N q _ hq hN a ha
  have hf' := hf.pos hq.le
  have he := le_envelope (loss F L) hq.le
    (hN.trans (le_self_pow₀ (hq.le.trans hN) (by decide : 2 ≠ 0)))
  have ht : 16*loss F L q*(1+log N)^2 ≤ C*(N:ℝ)^ε :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 16)) (sq_nonneg _)).trans (hc N (hq.le.trans hN))
  have hfin := finite ha hq.le hN (box_variation hf hb hq ha) (by positivity)
    (hm q hq a ha) hr (hl.1 _ hq.le)
  refine hfin.trans ?_
  rw [mul_assoc (C * (N:ℝ)^ε)]
  exact mul_le_mul_of_nonneg_right ht (mul_nonneg
    (zero_le_one.trans (scale_one q r)) (sqrt_nonneg _))

/-- Dependency on the earlier Box development, without redoing that argument. -/
theorem transfer_of_strict (hr : 0 < r)
    (box : BoxMoments.Leading.StrictRanges (fun _ : Fin 2 => 1))
    (moment : MomentInput r) : Conclusion r :=
  transfer hr (BH_of_strict box) moment

end BeyondBox.DivisorTransfer
