module

public import BeyondBox.Dilation.Round

/-!
# Long rectangles with the aspect parameter chosen before the scale
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Divisor BeyondBox.Pairs.Fourier
open scoped ContDiff Topology

namespace Dilation

variable {A B C D X δ t l q k K c u ε : ℝ} {r : ℚ} {Y i n : ℕ} {S : Finset ℕ}

variable {F : ℝ → ℝ} {L h s z : ℝ} {T : Finset (ℝ → ℝ)} {w : ℕ}

theorem fits (ha : exp A ≤ C) (hb : exp B ≤ C) (hx : 0 < X) (hk : 0 ≤ k) :
    Tail.Box C X k (exp (A-2*k)*X) (exp (B+2*k)*X) := by
  have hc := (exp_pos A).trans_le ha
  refine ⟨by positivity,by positivity,?_,?_⟩
  · have he := mul_le_mul ha hb (exp_pos _).le hc.le
    rw [← exp_add] at he
    rw [mul_mul_mul_comm,← exp_add,show A-2*k+(B+2*k)=A+B by ring,sq C,sq X]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  have he : exp (A-2*k) ≤ C*exp (2*k) :=
    (exp_le_exp.mpr (by linarith : A-2*k ≤ A)).trans
      (ha.trans (le_mul_of_one_le_right hc.le (one_le_exp (by positivity))))
  have hf : exp (B+2*k) ≤ C*exp (2*k) := by rw [exp_add]; gcongr
  linarith [mul_le_mul_of_nonneg_right he hx.le,mul_le_mul_of_nonneg_right hf hx.le]

theorem long (m : Mertens) (a : Tail.Mean) (hδ : 0 < δ) (hl : δ ≤ 1/2)
    (hc : 0 < c) (L : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℝ in atTop, ∀ A B, A ≤ L → B ≤ L →
      ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ u,
        |mass r u c X (A-2*k) (B+2*k) - c*exp (A+B)| ≤ ε := by
  let C := max 1 (max c (exp L))
  have hC : 1 ≤ C := le_max_left _ _
  have hu : c ≤ C := le_max_of_le_right (le_max_left _ _)
  have hm : exp L ≤ C := le_max_of_le_right (le_max_right _ _)
  obtain ⟨K,_,hK⟩ := Tail.rows m a hC hδ hl
  have hv := (tendsto_exp_neg_atTop_nhds_zero.const_mul (8*exp L)).add ((decay hδ).const_mul K)
  rw [mul_zero,mul_zero,add_zero] at hv
  filter_upwards [eventually_ge_atTop (0:ℝ),hv.eventually (gt_mem_nhds (half_pos hε))]
    with k hk hv
  intro A B hA hB
  have ha := (exp_le_exp.mpr hA).trans hm
  have hb := (exp_le_exp.mpr hB).trans hm
  have hf := (tendsto_id (α:=ℝ) (x:=atTop)).const_div_atTop ((exp (A-2*k)+exp (B+2*k))*c)
  filter_upwards [hK,hf.eventually (gt_mem_nhds (half_pos hε)),
    eventually_gt_atTop (0:ℝ)] with X hK hf hx
  intro r hw u
  have hi := rounded (hK r hw) hx hc hu hk (fits ha hb hx hk) u
  rw [show A-2*k+(B+2*k)=A+B by ring] at hi
  change 8*exp L*exp (-k) + K*exp (-(δ/16)*k) < ε/2 at hv
  have h₁ : 8*exp (k+(A-2*k)) ≤ 8*exp L*exp (-k) := by
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  refine hi.trans ?_
  exact (add_le_add (add_le_add h₁ le_rfl) hf.le).trans (by linarith)

end Dilation

end BeyondBox.Pairs
