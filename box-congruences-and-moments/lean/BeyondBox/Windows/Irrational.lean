module

public import BeyondBox.Windows.Jordan

/-!
# Dirichlet approximation with room for the extra logarithm
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Limit BeyondBox.Pairs.Dilation
open scoped Topology

namespace Thin

variable {α u l A B C X δ t c ε η ρ H : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}
variable {R D : ℝ → ℝ → Prop} {a b x y : ℝ} {f g : ℝ → ℝ → ℝ}
variable {s z d e : ℝ} {n p q m : ℕ}

theorem near_arc (h : Below α) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ NearArc ρ (constant α) δ := by
  obtain ⟨hi,κ,hκ,hu,hc⟩ := h
  let δ := (3-κ)/8
  have hd : 0 < δ := by unfold δ; linarith
  have hl : δ ≤ 1/2 := by unfold δ; linarith
  have hs : (1+2*δ)*(κ-1) ≤ 2-δ := by
    unfold δ
    nlinarith [sq_nonneg (3-κ)]
  refine ⟨δ,hd,hl,?_⟩
  intro ε he
  have ha := tendsto_exp_atTop.comp (tendsto_log_atTop.const_mul_atTop
    (show 0 < 2-δ by linarith))
  have hb := tendsto_exp_atBot.comp (tendsto_log_atTop.const_mul_atTop_of_neg
    (show -(δ/2) < 0 by linarith))
  filter_upwards [eventually_ge_atTop (1:ℝ),ha.eventually (Limit.lower hi hc),
    hb.eventually (gt_mem_nhds he),
    late.eventually (absorb (c:=1) zero_lt_one (show 0<δ/2 by positivity)),
    late.eventually (eventually_ge_atTop (0:ℝ)),eventually_gt_atTop (1:ℝ)] with X hx hh ht hs' hj hx'
  rintro β (rfl : β = α)
  intro H hH
  change 0 ≤ time X at hj
  change 1*time X ≤ (δ/2)*exp (1*time X) at hs'
  rw [one_mul,log_time hx'] at hs'
  have hi : H ≤ exp (δ/2*log X) :=
    hH.2.trans (exp_le_exp.mpr (le_trans
      (mul_le_of_le_one_left hj (by linarith : 1/2-ρ ≤ 1)) hs'))
  have hq := one_le_exp (mul_nonneg (by linarith : 0 ≤ 2-δ) (log_nonneg hx))
  obtain ⟨r,hr,hr'⟩ := approximate β hq
  obtain ⟨hw,hp⟩ := Limit.locate hκ hs hd hx (hh _ hr') hr
  refine ⟨r,hw,(precise (zero_lt_one.trans_le hx) hp hr').trans ?_⟩
  rw [le_div_iff₀ (zero_lt_one.trans_le hH.1)]
  refine (mul_le_mul_of_nonneg_left hi (exp_pos _).le).trans ?_
  rw [← exp_add,show -δ*log X+δ/2*log X=-(δ/2)*log X by ring]
  exact le_of_lt ht

theorem irrational (m : Mertens) (a : Tail.Mean) (s : Shiu) (h : Below α) (hρ : 0 < ρ) : ArcLaw ρ (constant α) := by
  obtain ⟨δ,hd,hl,hδ⟩ := near_arc h hρ
  exact Thin.law m a s hd hl hρ hδ


end Thin

end BeyondBox.Pairs
