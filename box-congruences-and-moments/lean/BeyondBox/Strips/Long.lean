module

public import BeyondBox.Strips.Round

/-!
# The long rectangle as the aspect ratio grows with the denominator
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

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

variable {η z x y a b' : ℝ}

def Allowed (ε X H : ℝ) := 1 ≤ H ∧ H ≤ width ε (time X)

def longError (C K J c ε : ℝ) :=
  8*C*exp 1*exp (-(7*ε)*J) + margin K J ε + (2*C*c)*exp (-1*J)

theorem long_zero (C K c : ℝ) (he : 0 < ε) :
    Tendsto (fun J => longError C K J c ε) atTop (𝓝 0) := by
  have hh := (((vanishes 0 (show 0 < 7*ε by positivity)).const_mul (8*C*exp 1)).add
    (margin_zero K he)).add ((vanishes 0 (by norm_num : (0:ℝ)<1)).const_mul (2*C*c))
  simpa only [longError,term,pow_zero,one_mul,mul_zero,add_zero] using hh

theorem grow (ht : H ≤ width ε J) (ha : exp A ≤ C) :
    8*exp (ε*J+(A-shiftSize J))*H ≤ 8*C*exp 1*exp (-(7*ε)*J) := by
  have he := (exp_pos _).trans_le ha
  have hh : exp (ε*J+(A-shiftSize J))*width ε J ≤ exp A*exp 1*exp (-(7*ε)*J) := by
    rw [width,← exp_add,← exp_add,← exp_add,exp_le_exp]
    linarith [shift_lower J]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans hh) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  gcongr

theorem long_bound (g : Scale ε X J) (h : Rows (3*C) X J H ε K r)
    (hp : 0 < H) (ht : H ≤ width ε J) (hc : 0 < c) (hu : c ≤ C)
    (f : Fits C J A B) (u : ℝ) :
    |amount r u c X H (A-shiftSize J) (B+shiftSize J) - c*exp (A+B)| ≤
      longError C K J c ε := by
  have hx := g.xp
  have hC := hc.trans_le hu
  have he := g.ep
  have hj := g.jp
  have hl := f.long hx g.big
  have hb := rounded h hx hp hc (by linarith) (by positivity) (box_long hl hx g.big hC ε) u
  rw [show A-shiftSize J+(B+shiftSize J)=A+B by ring,show -ε*(ε*J) = -ε^2*J by ring] at hb
  refine hb.trans (add_le_add (add_le_add (grow ht f.left) le_rfl) ?_)
  have ha := add_le_add hl.high hl.high'
  have hh : exp (A-shiftSize J)+exp (B+shiftSize J) ≤ 2*C*exp (J/2) :=
    (mul_le_mul_iff_left₀ hx).mp (by linarith)
  have hi : exp (J/2) ≤ exp (-1*J)*X := by
    conv => rhs; rhs; rw [← exp_log hx]
    rw [← exp_add,exp_le_exp]
    have hv : 1 ≤ stop ε J := by linarith [g.upper,g.lo]
    nlinarith [g.room]
  rw [div_le_iff₀ hx]
  linarith only [mul_le_mul_of_nonneg_right hh hc.le,
    mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*C*c by positivity)]

end Thin

end BeyondBox.Pairs
