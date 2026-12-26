module

public import BeyondBox.Tail.Costs

/-!
# Power saving in the small groups
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

def smallCost (C : ℝ) := 2428*C^3+24*C+6*(exp 2*C+1)

theorem small (m : Mertens) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hx : 0 < X)
    {y : ℝ} (hy : 1 ≤ y) (h : A*B ≤ top C X (y^8)) (hu : A+B ≤ 2*C*X*(y^8)^2)
    (hs : ∀ v ∈ s, In (r:ℝ) A B (gap C X (y^8)) v)
    {k : ℕ} (hk : Even k) (hk' : 3*(log (100*y^6)+2) ≤ k*log 2)
    (he : y^8*y*exp (k*(100*y^6)) ≤ X) :
    y^8 * y * s.card ≤ smallCost C * X := by
  have hp := zero_lt_one.trans_le hy
  have hh := transfer m ha hb (show 0 < gap C X (y^8) by unfold gap; positivity) hs
    (show 20 ≤ 32*y by linarith) (show 32*y ≤ 100*y^6 by
      linarith [show y ≤ y^6 by simpa using pow_le_pow_right₀ hy (by decide : 1 ≤ 6)])
    hk hk'
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ y^8*y)).trans ?_
  unfold smallCost
  linarith only [area ha hb hc hx hy h,boundary hc hx hy hu,sieved ha hb hc hx hy h,he]

theorem apply_small (m : Mertens) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hx : 0 < X)
    (hd : 1 ≤ D) (hl : δ ≤ 1/2) (h : A*B ≤ top C X D) (hu : A+B ≤ 2*C*X*D^2)
    (hs : ∀ v ∈ s, In (r:ℝ) A B (gap C X D) v)
    {k : ℕ} (hk : Even k) (hk' : 3*(log (100*root D^6)+2) ≤ k*log 2)
    (he : D*root D*exp (k*(100*root D^6)) ≤ X) :
    D*s.card ≤ smallCost C*X*exp (-(δ/16)*log D) := by
  obtain ⟨hy,hp⟩ := eighth hd
  have hh := small (s:=s) (r:=r) m ha hb hc hx hy (hp.symm ▸ h) (hp.symm ▸ hu)
    (hp.symm ▸ hs) hk hk' (by rw [hp]; exact he)
  rw [hp,mul_right_comm,root,← le_div_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by unfold smallCost; positivity))
  nlinarith [log_nonneg hd]

end Tail

end BeyondBox.Pairs
