module

public import BeyondBox.CrossDistribution.Rows
public import BeyondBox.CrossDistribution.Transfer

/-!
# Quadratic distribution on all the lifted test progressions
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.CrossBase
open scoped Classical

namespace BeyondBox.CrossDistribution

private theorem sizes (s : Scale) (h : 20 ≤ s.t) {P v : ℕ} (hp : 0 < P)
    (hp' : (P:ℝ) ≤ s.t) (hv : 0 < v) (hv' : (v:ℝ) ≤ s.t^270) :
    Sizes s.t (s.W/((v:ℝ)*P)) := by
  have ht := s.start
  have hw : 0 < s.W := (pow_pos (zero_lt_one.trans_le ht) 498).trans_le s.w
  have h₁ : (1:ℝ) ≤ (v:ℝ)*P := by exact_mod_cast Nat.mul_pos hv hp
  refine ⟨h,?_,(div_le_self hw.le h₁).trans s.wle⟩
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ s.t^200 * (s.t^270 * s.t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hv' hp' (by positivity) (by positivity))
        (by positivity)
    _ = s.t^471 := by ring
    _ ≤ s.t^498 := pow_le_pow_right₀ ht (by decide)
    _ ≤ _ := s.w

private theorem main_size (s : Scale) {P r n : ℕ} {K : ℝ} (hk : 0 < K) (hk' : K ≤ s.t)
    (hp : 0 < P) (hr : 0 < r) (hn : s.R ≤ n) :
    K*s.H / ((r:ℝ)*P*(n:ℝ)^2) ≤ s.t := by
  have h₁ : (1:ℝ) ≤ (r:ℝ)*P := by exact_mod_cast Nat.mul_pos hr hp
  have ht := zero_lt_one.trans_le s.start
  have hn' := s.r.trans hn
  have hnp := (pow_pos ht 500).trans_le hn'
  have hx : s.H ≤ (n:ℝ)^2 := by
    rw [Scale.H, show 1000 = 500*2 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hn' 2
  have hy := hx.trans (le_mul_of_one_le_left (sq_nonneg _) h₁)
  exact ((div_le_iff₀ (by positivity : 0 < (r:ℝ)*P*(n:ℝ)^2)).mpr
    (mul_le_mul_of_nonneg_left hy hk.le)).trans hk'

/-- Every large-scale failure of the common estimate produces the short
integer resonance of CrossBase. The bounds are uniform in the lifted modulus. -/
theorem distribution (et : ErdosTuran) (weyl : Weyl) {K : ℝ} {P : ℕ}
    (hk : 0 < K) (hp : 0 < P) : Distribution K P := by
  obtain ⟨T,hT⟩ := quadratic et weyl
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop K,
    eventually_ge_atTop (P:ℝ), eventually_ge_atTop 20] with X hx hK hP hx'
  intro s hs j θ r v n hr hv hv' hn hc hg hbad S hS
  have ht := zero_lt_one.trans_le s.start
  have hnp : 0 < n := by exact_mod_cast (pow_pos ht 500).trans_le (s.r.trans hn)
  have hz := sizes s (hx'.trans hs) hp (hP.trans hs) hv hv'
  obtain ⟨l⟩ := make_lift j θ v hc hg
  have ha : Avoid s.t (s.W/((v:ℝ)*P)) l.leading := by
    intro h hh hhi b
    exact lt_of_not_ge fun hb => hbad (l.resonant hnp h hh hhi b hb)
  have he := hT (hx.trans hs) hz ha l.offset (K*s.H / ((r:ℝ)*P*(n:ℝ)^2))
    (by unfold Scale.H; positivity)
    (main_size s hk (hK.trans hs) hp hr hn)
  rw [l.rows_eq hp hr hv hnp hc hg hk hS]
  rw [show K*s.H*s.W / ((r:ℝ)*v*(P:ℝ)^2*(n:ℝ)^2) =
      s.W/((v:ℝ)*P) * (K*s.H / ((r:ℝ)*P*(n:ℝ)^2)) by field_simp]
  refine he.trans ?_
  have hw : 0 < s.W := (pow_pos ht 498).trans_le s.w
  rw [div_div]
  exact div_le_div_of_nonneg_left hw.le (by positivity)
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (show (1:ℝ) ≤ P by exact_mod_cast hp)) (by positivity))

end BeyondBox.CrossDistribution
