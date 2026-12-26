module

public import BeyondBox.Examples.Subpower

/-!
# Simultaneous bounds for both digit constructions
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

theorem slack (h : Chain f) :
    ∀ᶠ n : ℕ in atTop, 5*(((n:ℝ)+1)*g (f n).den^3) ≤ Q f n := by
  filter_upwards [weighted h (by norm_num : (0:ℝ)<1/2),
    h.top.eventually (eventually_ge_atTop 25)] with n hn hh
  rw [← sqrt_eq_rpow] at hn
  have hl : 5 ≤ √(Q f n) := (le_sqrt (by norm_num) (qpos _ _).le).mpr (by linarith)
  exact (mul_le_mul hl hn (mul_nonneg (by positivity) (pow_nonneg (gnn _) 3))
    (sqrt_nonneg _)).trans_eq (mul_self_sqrt (qpos f n).le)

def Accept (F : Rule) (n : ℕ) (K H : ℝ) :=
  K*H*Q (sequence F) (n+1) < Q (sequence F) n^2

theorem accepted (F : Rule) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ H, 0 < H → H ≤ g (sequence F n).den^3 →
      Jump F n (((n:ℝ)+1)*H) → Accept F n K H := by
  filter_upwards [slack (chain F),tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2*K))] with n hn ht
  intro H hh he hj
  have hp := qpos (sequence F) n
  have hu := hj.upper (by positivity)
  have hl : 5*(((n:ℝ)+1)*H) ≤ Q (sequence F) n := by
    exact le_trans (by gcongr) hn
  have hi : 2*K < (n:ℝ)+1 := by change 2*K < (n:ℝ) at ht; linarith
  unfold Accept
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ (n:ℝ)+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hu hK.le,
    mul_le_mul_of_nonneg_left hl (mul_pos hK hp).le,
    mul_lt_mul_of_pos_right hi (pow_pos hp 2)]

theorem jumps (h : ∃ᶠ n : ℕ in atTop, ∃ H, 0 < H ∧ H ≤ g (sequence F n).den^3 ∧
    Jump F n (((n:ℝ)+1)*H)) : Jumps (sequence F) := by
  intro ε he
  refine (h.and_eventually (weighted (chain F) he)).mono ?_
  rintro n ⟨⟨H,hh,hl,hj⟩,hn⟩
  exact (hj.lower (by positivity)).trans (mul_le_mul_of_nonneg_right
    (le_trans (by gcongr) hn) (qpos _ _).le)

end Examples

end Endpoint

end BeyondBox.Pairs
