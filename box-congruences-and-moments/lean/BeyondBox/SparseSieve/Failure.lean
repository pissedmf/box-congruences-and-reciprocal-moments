module

public import BeyondBox.SparseSieve.Polygons

/-!
# Extraction of a fixed sign, multiplier and scaled rectangle
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter BeyondBox.Pairs.Limit BeyondBox.ApproxPath
open scoped Topology

def base (N : ℕ) := 1/20 * log N

theorem base_grows : Tendsto base atTop atTop :=
  (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop
    (by norm_num : (0:ℝ)<1/20)

theorem mag_base {N : ℕ} (hN : 0 < N) (a : ℝ) :
    mag (base N) a = (N:ℝ)^(a/20) := by
  rw [rpow_def_of_pos (Nat.cast_pos.mpr hN),mag,base]
  congr 1
  ring

theorem size_eq {N : ℕ} (hN : 0 < N) : mag (base N) 20 = N := by
  rw [mag_base hN]
  norm_num

def threshold (L s : ℝ) := s / mag L 22

/-- The centered statistic at the exponent 11/10. -/
def PairLaw (α s : ℝ) : Prop :=
  Tendsto (fun N : ℕ => ((pairs (symmetricHit α (threshold (base N) s)) N).card:ℝ) /
    mag (base N) 18) atTop (𝓝 s)

variable {α s : ℝ}

theorem pair_failure (hf : ¬ PairLaw α s) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ N : ℕ in atTop, ε*mag (base N) 18 <
      |((pairs (symmetricHit α (threshold (base N) s)) N).card:ℝ) -
        s*mag (base N) 18| := by
  by_contra h
  apply hf
  rw [PairLaw,Metric.tendsto_nhds]
  intro ε hε
  have hn : ¬∃ᶠ N : ℕ in atTop, ε/2*mag (base N) 18 <
      |((pairs (symmetricHit α (threshold (base N) s)) N).card:ℝ) -
        s*mag (base N) 18| := fun h' => h ⟨ε/2,by positivity,h'⟩
  filter_upwards [not_frequently.mp hn] with N hN
  have hp := mag_pos (base N) 18
  have he (c : ℝ) : c / mag (base N) 18 - s = (c-s*mag (base N) 18)/mag (base N) 18 := by
    field_simp
  rw [Real.dist_eq,he,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  exact (le_of_not_gt hN).trans_lt (mul_lt_mul_of_pos_right (by linarith) hp)

theorem small_threshold (s : ℝ) :
    ∀ᶠ N : ℕ in atTop, 2*threshold (base N) s < 1 := by
  filter_upwards [((mag_grows (by norm_num : (0:ℝ)<22)).comp base_grows).eventually
    (eventually_gt_atTop (2*s))] with N h
  rw [threshold,← mul_div_assoc,div_lt_one (mag_pos _ _)]
  exact h

theorem signed_failure (hα : Irrational α) (hs : 0 < s) (hf : ¬ PairLaw α s) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ j ∈ multipliers, ∃ x y : ℝ, ∃ σ ∈ signs,
      ∃ᶠ N : ℕ in atTop,
        RectangleFailure α (threshold (base N) s) (s*mag (base N) 18)
          (δ*mag (base N) 18) N j x y σ := by
  obtain ⟨ε,hε,hbad⟩ := pair_failure hf
  obtain ⟨m,hm⟩ := exists_nat_gt (20*s/ε)
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity : 0 < 20*s/ε) hm
  let δ := ε/(100*m)
  have hd : 0 < δ := by unfold δ; positivity
  have hsmall : 10*s/m+40*m*δ < ε := by
    have he : 40*m*δ = 2/5*ε := by unfold δ; field_simp; ring
    have hl : 10*s/m < ε/2 := (div_lt_iff₀ hm').mpr (by
      linarith [(div_lt_iff₀ hε).mp hm])
    linarith
  have hb : ∃ᶠ N : ℕ in atTop,
      ∃ j ∈ multipliers, ∃ x ∈ gridSites m, ∃ y ∈ gridSites m,
      ∃ σ ∈ signs, RectangleFailure α (threshold (base N) s) (s*mag (base N) 18)
        (δ*mag (base N) 18) N j x y σ := by
    refine (hbad.and_eventually ((eventually_gt_atTop (0:ℕ)).and (small_threshold s))).mono ?_
    rintro N ⟨hbad',hN,hθ⟩
    have hp := mag_pos (base N) 18
    refine failure_witness hN (Nat.cast_pos.mp hm') hα hθ (by positivity) (by positivity) ?_
    refine lt_trans ?_ hbad'
    exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_right hsmall hp)
  simp only [frequently_exists_finset] at hb
  obtain ⟨j,hj,x,_,y,_,σ,hσ,h⟩ := hb
  exact ⟨δ,hd,j,hj,x,y,σ,hσ,h⟩

end BeyondBox.SparseSieve
