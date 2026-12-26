module

public import BeyondBox.Discs.Balance
public import Mathlib.Tactic.Ring

/-!
# A heavy mark at zero

The error multiplies the total weight. It is harmless because the extra
weight at zero is chosen before the index in the limiting argument.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Classical

namespace BeyondBox.Discs

variable {ι : Type*} [Fintype ι] {x y r s : ℝ}

namespace Kernel

variable (D : Kernel ι) {w t : ι → ℝ} {o b : ι}

variable {D} {γ δ C Q : ℝ}

theorem Stops.estimate (T : D.Stops w o) (hw : ∀ i, 0 < w i)
    (a : ι → ℝ) (ha : ∑ j, a j = 0) (hb : D.atDepth o b 1 = 0)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (h : ∀ i, 0 ≤ D.variation a i (T.t i) + γ * D.atDepth i b (T.t i) + δ) :
    w o * D.variation a o 1 ≤ (∑ j, w j) * (γ + δ) := by
  let f i := w i * (D.variation a i (T.t i) + γ * D.atDepth i b (T.t i) + δ)
  have hl : f o ≤ ∑ i, f i :=
    single_le_sum (f := f) (fun i _ => mul_nonneg (hw i).le (h i)) (mem_univ o)
  have hs : ∑ i, f i = γ * D.mass w o 1 + (∑ j, w j) * δ := by
    have he (i : ι) : w i * (γ * D.atDepth i b (T.t i)) =
        γ * (w i * D.atDepth i b (T.t i)) := mul_left_comm _ _ _
    simp only [f,mul_add,sum_add_distrib,T.balance hw a ha,zero_add,he]
    rw [← mul_sum,T.column hw b,← sum_mul]
  have hm := D.upper hw o zero_le_one
  rw [mul_one] at hm
  refine le_trans ?_ (hl.trans (hs.trans_le ?_))
  · unfold f
    rw [T.fixed,hb,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ) (hw o).le
  rw [mul_add,mul_comm (∑ j, w j) γ]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hm hγ) _

theorem choose_weight (C : ℝ) (hx : γ < x) :
    ∃ Q δ : ℝ, 0 < Q ∧ 0 < δ ∧ (Q+C)*(γ+δ) < Q*x := by
  let δ := (x-γ)/2
  have hp : 0 < x-(γ+δ) := by unfold δ; linarith
  obtain ⟨Q,hQ⟩ := exists_nat_gt (C*(γ+δ)/(x-(γ+δ)))
  have h₀ := (div_lt_iff₀ hp).mp hQ
  refine ⟨(Q:ℝ)+1,δ,by positivity,by unfold δ;linarith,?_⟩
  linarith

theorem find_disc (hw : ∀ i, 0 < w i) (a : ι → ℝ) (ha : ∑ j, a j = 0)
    (hb : D.atDepth o b 1 = 0) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hx : γ < x)
    (hl : Q ≤ w o) (hu : ∑ j, w j ≤ Q+C)
    (hg : (Q+C)*(γ+δ) < Q*x) (hf : x ≤ D.variation a o 1) :
    ∃ i r, 0 ≤ r ∧ D.mass w i r ≤ Q+C ∧
      D.variation a i r + γ * D.atDepth i b r < -δ := by
  obtain ⟨T⟩ := D.stops hw o
  by_contra! hn
  have hh (i : ι) := hn i (T.t i) (T.nn i) (by
    rw [T.common]
    exact (D.upper hw o zero_le_one).trans (by rwa [mul_one]))
  have he := T.estimate hw a ha hb hγ hδ (fun i => by linarith only [hh i])
  exact hg.not_ge ((mul_le_mul_of_nonneg_right hl (hγ.trans hx.le)).trans
    ((mul_le_mul_of_nonneg_left hf (hw o).le).trans
      (he.trans (mul_le_mul_of_nonneg_right hu (add_nonneg hγ hδ)))))

end Kernel

end BeyondBox.Discs
