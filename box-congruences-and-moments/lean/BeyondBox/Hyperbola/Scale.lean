module

public import BeyondBox.Hyperbola.Periods

/-!
# Tracking interval lengths under divisibility constraints
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Endpoint
open scoped Topology

namespace Hyperbola

variable {a h : ℤ} {q d j b u v m n : ℕ} {x X y Y U V Z C : ℝ}

variable {D : ℝ}

theorem Local.global (hl : Local Z q a h D) (hq : 0 < q) (hz : 0 ≤ Z)
    (hx : 0 ≤ x) (hX : x ≤ X) (hy : 0 ≤ y) (hY : y ≤ Y) :
    |count a h q x X y Y - (X-x)*(Y-y)*D| ≤
      (1+X/q)*((1+Y/q)*(Z*√(q:ℝ))) := by
  have hp := hy.trans hY
  apply stretch hq (by positivity) _ hx hX
  intro u U hu hU hw
  rw [reflect,mul_comm (U-u)]
  apply stretch hq (by positivity) _ hy hY
  intro v V hv hV he
  rw [reflect,mul_comm (V-v)]
  exact hl _ _ _ _ hu hU hw hv hV he

structure Range (Z C : ℝ) (q : ℕ) : Prop where
  one : 1 ≤ Z
  c : 1 ≤ C
  pos : 0 < q
  lo : Z^199 ≤ (q:ℝ)
  hi : (q:ℝ) ≤ Z^202
  tau : (q.divisors.card:ℝ) ≤ Z

variable (r : Range Z C q)
include r

theorem Range.top (hX : X ≤ C*Z^200) : X/q ≤ C*Z := by
  have hc := zero_le_one.trans r.c
  have hz := zero_le_one.trans r.one
  have hq : 0 < (q:ℝ) := by exact_mod_cast r.pos
  rw [div_le_iff₀ hq]
  exact hX.trans (le_trans (by rw [show 200 = 199+1 by rfl, pow_succ]; ring_nf; exact le_rfl :
    C*Z^200 ≤ C*Z*Z^199) (mul_le_mul_of_nonneg_left r.lo (by positivity)))

omit r in
theorem rescale (hq : 0 < q) (hd : d ∣ q) (hm : m ∣ d) (hmn : d ≤ m*n)
    (hx : 0 ≤ X) :
    X/m/((q/d:ℕ):ℝ) ≤ X/q * n := by
  have hp := Nat.pos_of_dvd_of_pos hd hq
  have ht := Nat.pos_of_dvd_of_pos hm hp
  rw [Nat.cast_div_charZero hd]
  field_simp
  have he : (d:ℝ) ≤ m*n := by exact_mod_cast hmn
  nlinarith only [mul_le_mul_of_nonneg_left he hx]

def factor (C Z : ℝ) (n : ℕ) := 2*C*Z*n

theorem Range.factor_le (hd : d ∣ q) (hm : m ∣ d) (hmn : d ≤ m*n)
    (hx : 0 ≤ x) (hX : x ≤ X) (ht : X ≤ C*Z^200) :
    1+X/m/((q/d:ℕ):ℝ) ≤ factor C Z n ∧
    (X-x)/q * (1+(q:ℝ)/m/((q/d:ℕ):ℝ)) ≤ factor C Z n := by
  have hp := Nat.pos_of_dvd_of_pos hd r.pos
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_mul_pos_left (hp.trans_le hmn))
  have hq : 0 < (q:ℝ) := by exact_mod_cast r.pos
  have he := rescale r.pos hd hm hmn (hx.trans hX)
  have hf := rescale r.pos hd hm hmn hq.le
  rw [div_self hq.ne',one_mul] at hf
  have hu := r.top ht
  have hv := one_le_mul_of_one_le_of_one_le r.c r.one
  have hs := one_le_mul_of_one_le_of_one_le hv hn
  have hi := (div_le_div_of_nonneg_right (sub_le_self X hx) hq.le).trans hu
  unfold factor
  constructor
  · linarith only [he,hs,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n)]
  · have hh := mul_le_mul hi (show 1+(q:ℝ)/m/((q/d:ℕ):ℝ) ≤ 2*n by linarith)
      (by positivity) (zero_le_one.trans hv)
    linarith only [hh]

end Hyperbola

end BeyondBox.Pairs
