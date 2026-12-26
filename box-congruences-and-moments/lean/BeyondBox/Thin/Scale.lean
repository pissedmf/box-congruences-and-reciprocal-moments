module

public import BeyondBox.Thin.Transfer

/-!
# Scales for shrinking arcs and the two ranges of row sums
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

def time (X : ℝ) := log (log X)

def start (ε J : ℝ) := 100/ε * J

def stop (ε J : ℝ) := exp ((1-4*ε)*J)

def width (ε J : ℝ) := exp ((1/2-8*ε)*J)

structure Loss (δ ε : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/2
  ep : 0 < ε
  limit : ε ≤ δ/128

theorem Loss.tiny (e : Loss δ ε) : ε ≤ 1/100 := by linarith [e.limit,e.small]

theorem late : Tendsto time atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop

theorem log_time (hx : 1 < X) : exp (time X) = log X := exp_log (log_pos hx)

theorem absorb {c a : ℝ} (ha : 0 < a) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ J : ℝ in atTop, c * J ≤ b * exp (a * J) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (2*c/(b*a^2))] with t ht hh
  rw [div_le_iff₀ (by positivity)] at hh
  have he := pow_div_factorial_le_exp (a*t) (by positivity) 2
  norm_num at he
  linarith only [mul_le_mul_of_nonneg_right hh ht,mul_le_mul_of_nonneg_left he hb.le]

theorem compare {a b c d : ℝ} (h : a < b) (hd : 0 < d) :
    ∀ᶠ J : ℝ in atTop, c * J * exp (a * J) ≤ d * exp (b * J) := by
  filter_upwards [absorb (c:=c) (sub_pos.mpr h) hd] with t ht
  exact (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans_eq (by
    rw [mul_assoc,← exp_add,show (b-a)*t+a*t=b*t by ring])

structure Scale (ε X J : ℝ) : Prop where
  base : 1 < X
  time : exp J = log X
  big : 1 ≤ J
  ep : 0 < ε
  small : ε ≤ 1/100
  lower : 20*J ≤ start ε J
  upper : start ε J ≤ stop ε J
  room : 10^6 * J * stop ε J ≤ log X

variable (g : Scale ε X J)
include g

theorem Scale.xp : 0 < X := by linarith [g.base]

theorem Scale.jp : 0 < J := by linarith [g.big]

theorem Scale.lo : 20 ≤ start ε J := by linarith [g.big,g.lower]

theorem Scale.hi : log (stop ε J) ≤ J := by
  rw [stop,log_exp]
  nlinarith [g.jp,g.ep]

theorem Scale.depth : Depth (start ε J) (stop ε J) (order J) :=
  ⟨g.lo,g.upper,even_order _,deep g.big (by linarith [g.hi,g.big])⟩

theorem Scale.space :
    exp (((order J:ℝ)+2)*stop ε J) ≤ X / exp (8*J) := by
  have hv : 1 ≤ stop ε J := by linarith [g.lo,g.upper]
  have hj := g.jp
  rw [le_div_iff₀ (exp_pos _),← exp_add,← le_log_iff_exp_le g.xp]
  have hh := mul_le_mul_of_nonneg_right (Size.volume hj.le) (zero_le_one.trans hv)
  linarith [g.big,g.room,mul_le_mul_of_nonneg_left hv hj.le,
    mul_le_mul_of_nonneg_right g.big (zero_le_one.trans hv)]

omit g in
theorem scales (he : 0 < ε) (hu : ε ≤ 1/100) :
    ∀ᶠ X : ℝ in atTop, Scale ε X (time X) := by
  have ht : 20 ≤ 100/ε := (le_div_iff₀ he).mpr (by linarith)
  filter_upwards [eventually_gt_atTop (1:ℝ),late.eventually (eventually_ge_atTop (1:ℝ)),
    late.eventually (absorb (c:=100/ε) (show 0 < 1-4*ε by linarith) zero_lt_one),
    late.eventually (compare (c:=10^6) (show 1-4*ε < 1 by linarith) zero_lt_one)]
    with X hx hj h₁ h₂
  change 1 ≤ time X at hj
  refine ⟨hx,log_time hx,hj,he,hu,mul_le_mul_of_nonneg_right ht (zero_le_one.trans hj),?_,?_⟩
  · simpa only [start,stop,one_mul] using h₁
  rw [← log_time hx]
  simpa only [start,stop,one_mul] using h₂

end Thin

end BeyondBox.Pairs
