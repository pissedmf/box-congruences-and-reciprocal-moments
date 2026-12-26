module

public import BeyondBox.Drift.Near

/-!
# The uniform product law under the arithmetic criterion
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

theorem power_scale {p : ℝ → Prop} (h : ∀ᶠ Z : ℝ in atTop, p (Z^200)) :
    ∀ᶠ N : ℝ in atTop, p N := by
  have ht := tendsto_exp_atTop.comp (tendsto_log_atTop.const_mul_atTop
    (show 0 < (1/200:ℝ) by norm_num))
  filter_upwards [ht.eventually h,eventually_gt_atTop (0:ℝ)] with N hh hn
  have he : exp (1/200*log N)^200 = N := by
    rw [← exp_natCast_mul,← mul_assoc]
    norm_num
    exact exp_log hn
  exact he ▸ (show p (exp (1/200*log N)^200) from hh)

theorem law (m : Mertens) (a : Tail.Mean) (u : UnitEstimate)
    (hi : Irrational α) (h : Regular α) :
    Limit.Law (constant α) := by
  intro A B c ε ha hb hc he
  let C := 1+A+B+A*B
  let ρ := ε/(26*(A*B))
  let δ := min ρ (c/4)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ c/4 := min_le_right _ _
  have h₁ : A ≤ C := by unfold C; nlinarith
  have h₂ : B ≤ C := by unfold C; nlinarith
  have h₃ : A*B ≤ C := by unfold C; linarith
  have hC : 1 ≤ C := by unfold C; nlinarith
  have ht := (tendsto_pow_atTop (α:=ℝ) (by decide : 7 ≠ 0)).const_div_atTop (cost A B C)
  have hN := tendsto_pow_atTop (α:=ℝ) (by decide : 200 ≠ 0)
  apply power_scale
  filter_upwards [choose_fraction hi h (2*c/(ρ^3*(A*B))),unit_local u,divisor_limit,
    eventually_ge_atTop (C+2*c),eventually_gt_atTop (2*C/δ),ht.eventually
    (gt_mem_nhds (half_pos he)),hN.eventually (bulk_law m a ha hb hc he)]
    with Z hq hu hv hZ hZ' ht' hw
  intro β hβ t P hp
  change β = α at hβ
  subst β
  obtain ⟨r,hl,hh,hr,hs⟩ := hq
  have hz : 1 ≤ Z := by linarith
  rcases le_total (Z^202) (r.den:ℝ) with hk|hk
  · exact hw _ (enter_bulk hz hk hh hr) t P hp
  have hR : Range Z C r.den := ⟨hz,hC,r.den_pos,hl,hk,hv _ r.den_pos hk⟩
  refine (small hu hR hi ha hb h₁ h₂ h₃ hc hρ hδ hd hZ hZ' hp hr hs).trans_lt ?_
  have h₀ : ρ*(26*(A*B)) = ε := div_mul_cancel₀ _ (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right (show δ ≤ ρ from min_le_left _ _) (mul_pos ha hb).le
  change cost A B C/Z^7 < ε/2 at ht'
  linarith only [h₀,h₄,ht']

end Drift

end BeyondBox.Pairs
