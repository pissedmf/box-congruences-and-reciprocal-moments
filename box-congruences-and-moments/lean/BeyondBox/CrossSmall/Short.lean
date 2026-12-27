module

public import BeyondBox.CrossSmall.Sizes

/-!
# Nonresonance of the initial and small-prime tests
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossSmall

open BeyondBox.TwistAsymptotic BeyondBox.CrossBase

variable {A B : ℤ} {s : Scale} {P : ℕ} {z : Triple}

theorem cubic_small (hP : 0 < P) (ht : threshold A B P ≤ s.t) (hz : Good A B P s z) :
    (1 + |A| + |B|) * ⌊s.t^160⌋^3 < (z.q:ℤ)^2 := by
  have h1 : 1 < s.t := by
    have hP' : (1:ℝ) ≤ P := by exact_mod_cast hP
    linarith [(C_ge hP).trans (C_le ht)]
  have h2 : 1 + |(A:ℝ)| + |(B:ℝ)| ≤ s.t := (le_max_right _ _).trans ht
  have h3 := Int.floor_le (s.t^160)
  have h0 : 0 ≤ (⌊s.t^160⌋:ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity : 0 ≤ s.t^160)
  have h4 : (1 + |(A:ℝ)| + |(B:ℝ)|) * (⌊s.t^160⌋:ℝ)^3 < (z.q:ℝ)^2 := by
    calc
      _ ≤ s.t * (s.t^160)^3 := by gcongr
      _ = s.t^481 := by ring
      _ < s.t^1000 := pow_lt_pow_right₀ h1 (by norm_num)
      _ ≤ _ := q_lower hz
  exact_mod_cast h4

theorem not_resonant (hP : 0 < P) (ht : threshold A B P ≤ s.t) (hz : Good A B P s z)
    {r v n θ : ℕ} (hv : 0 < v) (hr : (r:ℝ) ≤ s.t^20) (hv' : (v:ℝ) ≤ s.t^20)
    (hd : z.q ∣ n) (hn : (n:ℝ) ≤ (z.q:ℝ)*s.t^20)
    (hl : (z.q:ℤ)^2 ∣ (θ:ℤ)-z.θ) : ¬ Resonant s P z.j θ r v n := by
  rintro ⟨k,x,hk,hk',he,hx⟩
  have hbal : Balanced A B z.θ z.q ⌊s.t^160⌋ := by
    intro a ha
    obtain ⟨b,hb,hc,hu⟩ := hz.balanced a ha
    exact ⟨b,hb,hc,(Int.floor_mono (pow_le_pow_right₀ s.start (show 160 ≤ 400 by norm_num))).trans_lt hu⟩
  have hj := jpos hz
  refine no_short_vector hz.root hbal ?_ ?_ (x_small ht hz hr hv' hn hx)
    (y_small hP ht hz hv' hk') (cubic_small hP ht hz)
  · have hd' : (z.q:ℤ)^2 ∣ (n:ℤ)^2 := pow_dvd_pow_of_dvd (by exact_mod_cast hd) _
    convert dvd_add (hd'.trans he) (dvd_mul_of_dvd_left hl ((k:ℤ)*z.j*(v:ℤ)^2*P)) using 1
    ring
  · positivity

end BeyondBox.CrossSmall
