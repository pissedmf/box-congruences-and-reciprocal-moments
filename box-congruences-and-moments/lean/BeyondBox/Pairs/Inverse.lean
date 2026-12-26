module

public import BeyondBox.Pairs.Grid

/-!
# From ordinary Fourier inversion and decay to a finite packet
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter MeasureTheory
open scoped Topology

namespace Fourier

variable {W H : ℝ → ℂ} {C q : ℝ}

def Inverts (H W : ℝ → ℂ) : Prop :=
  ∀ x, Tendsto (fun a => ∫ t in (0:ℝ)..a, integrand W x t) atTop (𝓝 (H x))

structure Transform (H W : ℝ → ℂ) (C : ℝ) : Prop where
  pos : 0 < C
  cont : Continuous W
  small : ∀ t, ‖W t‖ ≤ C*|t|
  large : ∀ t, 1 ≤ |t| → ‖W t‖ ≤ C/|t|^(10080+1 : ℕ)
  inverse : Inverts H W

variable (T : Transform H W C)
include T

theorem Transform.continuous (x : ℝ) : Continuous (integrand W x) := by
  have := T.cont
  unfold integrand wave
  fun_prop

theorem Transform.bounds (x : ℝ) (t : ℝ) (ht : 1 ≤ t) :
    ‖integrand W x t‖ ≤ (2*C)/t^(10080+1 : ℕ) := by
  have ha := T.large t (by exact ht.trans (le_abs_self _))
  have hb := T.large (-t) (by rw [abs_neg]; exact ht.trans (le_abs_self _))
  rw [abs_of_nonneg (show 0 ≤ t by linarith)] at ha
  rw [abs_neg,abs_of_nonneg (show 0 ≤ t by linarith)] at hb
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,abs_wave,abs_wave,mul_one,mul_one,two_mul,add_div]
  exact add_le_add ha hb

theorem Transform.approx (x : ℝ) (hq : 2 < exp q) :
    ∀ᶠ n : ℕ in atTop,
      ‖H x - quad (integrand W x) (exp q) n‖ ≤ (5*C) * exp (-10080*q) := by
  have hc := T.pos
  have ht := cut (T.continuous x) (by positivity) (by decide) (T.bounds x)
    (T.inverse x) (show 1 ≤ exp q by linarith)
  have he : 2*(2*C)/(exp q)^10080 = 4*C*exp (-10080*q) := by
    rw [← exp_ofNat_mul,neg_mul,exp_neg,← div_eq_mul_inv]
    congr 1
    ring
  rw [he] at ht
  filter_upwards [partition (T.continuous x) (exp_pos q)
    (show 0 < C * exp (-10080*q) by positivity)] with n hn
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ t in (0:ℝ)..exp q, integrand W x t) _).trans ?_
  exact (add_le_add ht hn).trans_eq (by ring)

theorem Transform.packet (hq : 2 < exp q) : Packet H q (5*C) := by
  intro X
  have h := (tendsto_natCast_atTop_atTop.atTop_div_const (exp_pos q)).eventually
    (eventually_ge_atTop (exp (10000*q)))
  have hX : ∀ᶠ n : ℕ in atTop, ∀ x ∈ X,
      ‖H x - quad (integrand W x) (exp q) n‖ ≤ (5*C) * exp (-10080*q) :=
    X.eventually_all.mpr fun x _ => T.approx x hq
  obtain ⟨n,hn,hx⟩ := (h.and hX).exists
  let S : Scale := ⟨q,n / exp q,hq,hn⟩
  refine ⟨S,nodes n,weights W S.P,rfl,limited (exp_pos q),?_,?_⟩
  · intro k _
    apply (control T.small S.period_pos k).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [T.pos]) (abs_nonneg _)) (sq_nonneg _)
  intro y hy
  rw [show S.P = n / exp q from rfl,evaluate]
  exact hx y hy

end Fourier

end BeyondBox.Pairs
