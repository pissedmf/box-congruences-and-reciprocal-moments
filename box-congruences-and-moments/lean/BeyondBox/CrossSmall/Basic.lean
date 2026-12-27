module

public import BeyondBox.CrossBase.Main

/-!
# Sizes of short resonances and exceptional witnesses
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossSmall

open BeyondBox.TwistAsymptotic BeyondBox.CrossBase

variable {A B : ℤ} {s : Scale} {P : ℕ} {z : Triple}

def C (P : ℕ) : ℝ := 1024 * (P:ℝ)^2

def threshold (A B : ℤ) (P : ℕ) : ℝ := max (C P) (1 + |(A:ℝ)| + |(B:ℝ)|)

structure Witness (A B : ℤ) (P : ℕ) (s : Scale) (z : Triple) (p : ℕ) (M : ℝ)
    (w : ℤ × ℕ) (g : ℕ) (v : ℤ × ℤ) (m : ℕ) : Prop where
  ypos : 0 < w.2
  pdvd : p ∣ w.2
  cong : (z.q : ℤ)^2 ∣ w.1 - (z.θ:ℤ)*w.2
  qdvd : (z.q : ℤ)^2 ∣ binary A B w.1 w.2
  nz : binary A B w.1 w.2 ≠ 0
  xle : |(w.1:ℝ)| ≤ C P * s.t^51 * M^2
  yle : (w.2:ℝ) ≤ C P * s.t^62 * M
  gpos : 0 < g
  left : w.1 = (g:ℤ)*v.1
  right : (w.2:ℤ) = (g:ℤ)*v.2
  prim : IsCoprime v.1 v.2
  vpos : 0 < v.2
  vnz : binary A B v.1 v.2 ≠ 0
  mpos : 0 < m
  sq : (m:ℤ)^2 ∣ v.2 * binary A B v.1 v.2
  qle : z.q ≤ g*m

theorem C_pos (hP : 0 < P) : 0 < C P := by unfold C; positivity

theorem C_ge (hP : 0 < P) : 4 * (P:ℝ) ≤ C P := by
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  unfold C
  nlinarith

theorem C_le (ht : threshold A B P ≤ s.t) : C P ≤ s.t := (le_max_left _ _).trans ht

theorem tpos (s : Scale) : 0 < s.t := zero_lt_one.trans_le s.start

theorem wpos (s : Scale) : 0 < s.W := (pow_pos (tpos s) _).trans_le s.w

theorem qpos (hz : Good A B P s z) : 0 < z.q := by
  have h : (0:ℝ) < z.q := (pow_pos (tpos s) 500).trans_le (s.r.trans hz.q)
  exact_mod_cast h

theorem jpos (hz : Good A B P s z) : 0 < z.j := by
  have h : (0:ℝ) < z.j := (pow_pos (tpos s) 2).trans_le (s.j.trans hz.j)
  exact_mod_cast h

theorem q_upper (hz : Good A B P s z) : (z.q:ℝ)^2 ≤ 64 * s.t ^ 1007 := by
  calc
    _ ≤ (8*s.R)^2 := by gcongr; exact hz.qlt.le
    _ = 64 * s.R^2 := by ring
    _ ≤ _ := by gcongr; exact s.rle

theorem q_lower (hz : Good A B P s z) : s.t^1000 ≤ (z.q:ℝ)^2 := by
  rw [show (1000:ℕ) = 500 * 2 by norm_num, pow_mul]
  have hp := tpos s
  gcongr
  exact s.r.trans hz.q

theorem j_upper (hz : Good A B P s z) : (z.j:ℝ) ≤ 2*s.t^4 :=
  hz.jlt.le.trans (mul_le_mul_of_nonneg_left s.jle (by norm_num))

end BeyondBox.CrossSmall
