module

public import BeyondBox.ModularMoment.Delivery
public import BeyondBox.ModularMoment.Rational
public import BeyondBox.ModularMoment.Choose

/-!
# From the centered sixth moment to quadratic pair correlation
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

open Limit

variable {α s : ℝ}

theorem law (h : SixthInput) (hi : Irrational α)
    (ht : ∀ κ : ℝ, 2 < κ → ¬ LiouvilleWith κ α) : Law (constant α) := by
  obtain ⟨τ,hτ,hu,hs⟩ := available h
  intro A B c ε ha hb hc he
  let η := min (c/4) (ε/(8*A*B))
  have hi' : 0 < η := by unfold η; positivity
  have hj : η ≤ c/4 := min_le_left _ _
  have hk : η*(8*A*B) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hg := tendsto_rpow_atTop hτ
  have hv := ((tendsto_pow_atTop (α:=ℝ) (by decide : 3 ≠ 0)).comp hg).const_div_atTop 33
  filter_upwards [hs, stage_eventually hτ hu, hg.eventually (eventually_ge_atTop A),
    hg.eventually (eventually_ge_atTop B),hg.eventually (eventually_ge_atTop (c+2*η)),
    hv.eventually (gt_mem_nhds (half_pos he)),
    near hτ hu hi (ht _ (by linarith)) (η/(2*A*B)) (by positivity)]
    with N hsup st hA hB hc' hv' happ
  intro β hβ u P hP
  change β = α at hβ
  subst β
  obtain ⟨r,ho,hw,hr⟩ := happ
  obtain ⟨H,hH⟩ := hsup r.den ho hw
  obtain ⟨h₁,h₂⟩ := shadow hP st.N_pos ha hb hi' hr
  have hl := (rational hH (by linarith : 0 < c-2*η) (by linarith)
    ha hA hb hB st.R_le (u+η/N)).trans_lt hv'
  have hm := (rational hH (by positivity : 0 < c+2*η) hc'
    ha hA hb hB st.R_le (u-η/N)).trans_lt hv'
  have h₃ := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card h₁)) st.N_pos.le
  have h₄ := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card h₂)) st.N_pos.le
  exact abs_lt.mpr ⟨by linarith only [he,hk,h₃,(abs_lt.mp hl).1],
    by linarith only [he,hk,h₄,(abs_lt.mp hm).2]⟩

theorem dilations (h : SixthInput) (hi : Irrational α)
    (ht : exponent α ≤ (2:ℝ)) : Dilations α := by
  intro d hd
  apply law h (hi.mul_natCast hd.ne')
  intro κ hk hl
  have he := le_exponent ((LiouvilleWith.mul_nat_iff hd.ne').mp hl)
  exact hk.not_ge (EReal.coe_le_coe_iff.mp (he.trans ht))

/-- C01, Proposition 3. Only the open centered moment is used beyond
the checked arithmetic and the irrationality assumptions. -/
theorem pair_correlation (h : SixthInput) (hi : Irrational α)
    (ht : exponent α ≤ (2:ℝ)) (hs : 0 ≤ s) :
    Tendsto (statistic α s) atTop (𝓝 s) := by
  rcases hs.eq_or_lt with hs|hs
  · subst s
    simpa only [funext (vanishes hi)] using
      (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  rw [Metric.tendsto_nhds]
  intro ε he
  have h' := (dilations h hi ht).same (show 0 < 2*s by positivity) he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h',
    eventually_gt_atTop (0:ℕ)] with N hu hn
  have hv := hu _ _ (on_closed α (-(s/N)) (2*s/N))
  rw [Real.dist_eq,statistic,centered,bijection _ hn]
  rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hv

end BeyondBox.ModularMoment.Pair
