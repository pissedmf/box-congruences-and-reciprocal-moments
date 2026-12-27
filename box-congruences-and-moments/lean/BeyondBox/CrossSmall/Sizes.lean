module

public import BeyondBox.CrossSmall.Basic

/-!
# Quantitative resonance bounds on the common scale
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossSmall

open BeyondBox.TwistAsymptotic BeyondBox.CrossBase

variable {A B : ℤ} {s : Scale} {P : ℕ} {z : Triple}

private theorem ratio_bound (hz : Good A B P s z) {n v : ℕ} {d : ℝ}
    (hn : (n:ℝ) ≤ (z.q:ℝ)*d) :
    4*(n:ℝ)^2*s.t^40 / (s.W/((v:ℝ)*P))^2 ≤ 256 * (P:ℝ)^2 * s.t^51 * (v:ℝ)^2 * d^2 := by
  have hp := tpos s
  have hw := wpos s
  rw [div_pow, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ 4*((z.q:ℝ)*d)^2*s.t^40 * ((v:ℝ)*P)^2 := by gcongr
    _ = 4*(z.q:ℝ)^2*d^2*s.t^40 * ((v:ℝ)*P)^2 := by ring
    _ ≤ 4*(64*s.t^1007)*d^2*s.t^40 * ((v:ℝ)*P)^2 := by gcongr; exact q_upper hz
    _ = 256 * (P:ℝ)^2 * s.t^51 * (v:ℝ)^2 * d^2 * (s.t^498)^2 := by ring
    _ ≤ _ := by gcongr; exact s.w

theorem x_small (ht : threshold A B P ≤ s.t)
    (hz : Good A B P s z) {n v r : ℕ} {x : ℤ}
    (hr : (r:ℝ) ≤ s.t^20) (hv : (v:ℝ) ≤ s.t^20)
    (hn : (n:ℝ) ≤ (z.q:ℝ)*s.t^20)
    (hx : |(x:ℝ)| ≤ 4*(n:ℝ)^2*s.t^40 / (s.W/((v:ℝ)*P))^2) :
    |((r:ℤ)*x:ℤ)| ≤ ⌊s.t^160⌋ := by
  have hp := tpos s
  have hc : 256 * (P:ℝ)^2 ≤ s.t := by
    apply le_trans _ (C_le ht)
    unfold C
    nlinarith [sq_nonneg (P:ℝ)]
  have h := hx.trans (ratio_bound hz hn)
  apply Int.le_floor.mpr
  rw [Int.cast_abs,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ))]
  calc
    _ ≤ (r:ℝ) * (256*(P:ℝ)^2*s.t^51*(v:ℝ)^2*(s.t^20)^2) := by gcongr
    _ ≤ s.t^20 * (s.t*s.t^51*(s.t^20)^2*(s.t^20)^2) := by gcongr
    _ = s.t^152 := by ring
    _ ≤ _ := pow_le_pow_right₀ s.start (by norm_num)

theorem y_small (hP : 0 < P) (ht : threshold A B P ≤ s.t)
    (hz : Good A B P s z) {v k : ℕ} (hv : (v:ℝ) ≤ s.t^20) (hk : (k:ℝ) ≤ s.t^58) :
    (k:ℤ)*z.j*(v:ℤ)^2*P ≤ ⌊s.t^160⌋ := by
  have hp := tpos s
  have hc := (C_ge hP).trans (C_le ht)
  apply Int.le_floor.mpr
  push_cast
  calc
    _ ≤ s.t^58*(2*s.t^4)*(s.t^20)^2*(P:ℝ) := by gcongr; exact j_upper hz
    _ = (2*(P:ℝ))*s.t^102 := by ring
    _ ≤ s.t*s.t^102 := by gcongr; linarith
    _ = s.t^103 := by ring
    _ ≤ _ := pow_le_pow_right₀ s.start (by norm_num)

theorem x_large (hz : Good A B P s z) {p : ℕ} {M : ℝ} {x : ℤ}
    (hm : (p:ℝ) < 2*M)
    (hx : |(x:ℝ)| ≤ 4*(z.q:ℝ)^2*s.t^40 / (s.W/((p:ℝ)*P))^2) :
    |(x:ℝ)| ≤ C P * s.t^51 * M^2 := by
  have ht := tpos s
  calc
    _ ≤ 256*(P:ℝ)^2*s.t^51*(p:ℝ)^2*1^2 :=
      hx.trans (ratio_bound hz (by rw [mul_one]))
    _ ≤ 256*(P:ℝ)^2*s.t^51*(2*M)^2*1^2 := by gcongr
    _ = _ := by unfold C; ring

theorem y_large (hP : 0 < P) (hz : Good A B P s z) {p k : ℕ} {M : ℝ}
    (hm : (p:ℝ) < 2*M) (hk : (k:ℝ) ≤ s.t^58) :
    (↑(k*z.j*p*P):ℝ) ≤ C P * s.t^62 * M := by
  have ht := tpos s
  have hm' : 0 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) p]
  push_cast
  calc
    _ ≤ s.t^58*(2*s.t^4)*(2*M)*(P:ℝ) := by gcongr; exact j_upper hz
    _ = (4*(P:ℝ))*s.t^62*M := by ring
    _ ≤ _ := by gcongr; exact C_ge hP

end BeyondBox.CrossSmall
