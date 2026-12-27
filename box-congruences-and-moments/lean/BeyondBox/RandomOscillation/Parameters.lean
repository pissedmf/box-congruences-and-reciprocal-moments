module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Parameter choices for one construction and for independent sums
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Classical

namespace BeyondBox.RandomOscillation

/-- C08, rates for moment order `m` and integrability exponent `p`. We
write `L=l+1` and `δ=exp(-d)`. A stronger choice of `d` makes the many-charge
case fit each individual profile estimate, using only `Q ≤ mn`. -/
structure Rates (m : ℕ) (p h b ρ M Δ χ : ℝ) where
  a : ℝ
  z : ℝ
  η : ℝ
  l : ℕ
  d : ℝ
  p_one : 1 ≤ p
  h_pos : 0 < h
  M_one : 1 ≤ M
  a_pos : 0 < a
  above : χ < a
  z_pos : 0 < z
  z_small : z < 1
  gap : a < (1-z)*h*p
  power : 12*a + 6 ≤ z*b*log m
  η_pos : 0 < η
  ρ_budget : 3*η ≤ ρ
  entropy : 3*m*η*log M ≤ 1
  overhead : 1 ≤ η * (l+1 : ℝ)
  digit_gap : exp (-(a*(l+1 : ℝ))) ≤ Δ/4
  d_pos : 0 < d
  charge : (m*h + 12*a + 5) * (l+1 : ℝ) ≤ d*η

/-- The same large even order can be taken for a finite family of
constructions, since no parity constraint enters this choice. -/
theorem eventually_rates {p h b ρ M Δ χ : ℝ} (hp : 1 ≤ p)
    (hχ : 0 < χ) (hh : χ < h*p) (hb : 0 < b) (hρ : 0 < ρ)
    (hM : 1 ≤ M) (hΔ : 0 < Δ) :
    ∀ᶠ m : ℕ in atTop, Nonempty (Rates m p h b ρ M Δ χ) := by
  have hp' : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hh' : 0 < h := pos_of_mul_pos_left (hχ.trans hh) hp'.le
  obtain ⟨a,ha,ha'⟩ := exists_between hh
  have ha0 := hχ.trans ha
  obtain ⟨z,hz,hz'⟩ := exists_between (show 0 < (h*p-a)/(h*p) by
    exact div_pos (sub_pos.mpr ha') (by positivity))
  have hz1 : z < 1 := hz'.trans ((div_lt_one (by positivity)).mpr (by linarith))
  have hgap : a < (1-z)*h*p := by
    have hgap' := (lt_div_iff₀ (show 0 < h*p by positivity)).mp hz'
    linarith
  have hlog : Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop ((12*a+6)/(z*b)))] with m hm
  have hpow := (div_le_iff₀' (show 0 < z*b by positivity)).mp hm
  have hlogM : 0 ≤ log M := log_nonneg hM
  obtain ⟨η,hη,hη'⟩ := exists_between (show 0 < min (ρ/3) (1/(3*m*log M + 1)) by
    exact lt_min (by positivity) (by positivity))
  have hρ' : 3*η ≤ ρ := by linarith [(lt_min_iff.mp hη').1]
  have he : 3*m*η*log M ≤ 1 := by
    have hs := (lt_div_iff₀ (show 0 < 3*m*log M+1 by positivity)).mp (lt_min_iff.mp hη').2
    linarith
  obtain ⟨l,hl⟩ := exists_nat_gt (max (1/η) (-(log (Δ/4))/a))
  have hL : 1 ≤ η * (l+1 : ℝ) :=
    (div_le_iff₀' hη).mp (by linarith [(max_lt_iff.mp hl).1])
  have hcut : exp (-(a*(l+1 : ℝ))) ≤ Δ/4 := by
    rw [← exp_log (show 0 < Δ/4 by positivity), exp_le_exp]
    have hbound := (div_lt_iff₀' ha0).mp (max_lt_iff.mp hl).2
    linarith
  refine ⟨⟨a,z,η,l,(m*h + 12*a + 5) * (l+1 : ℝ) / η,
    hp,hh',hM,ha0,ha,hz,hz1,hgap,hpow,hη,hρ',he,hL,hcut,by positivity,?_⟩⟩
  rw [div_mul_cancel₀ _ hη.ne']

end BeyondBox.RandomOscillation
