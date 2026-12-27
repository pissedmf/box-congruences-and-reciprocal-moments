module

public import BeyondBox.HyperTranslate.AllRows
public import BeyondBox.HyperTranslate.Rates

/-!
# Single-coordinate upper bounds on a continuum of scales
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.HyperTranslate

open HyperCompletion

variable {q U H K : ℕ → ℕ} {a : ℕ → ℤ} {b c : ℝ}

def RowPower (b c v : ℝ) : Prop :=
  ∀ (q H K : ℕ → ℕ) (a : ℕ → ℤ),
    Tendsto q atTop atTop → logScale q H b → logScale q K c →
    (∀ᶠ n in atTop, IsCoprime (a n) (q n : ℤ)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : ℕ,
      row (a n) (q n) (H n) (H n) (K n) x / q n ≤ (q n:ℝ)^(v+ε)

/-- The lengths need only have the same logarithmic exponent. -/
theorem row_rectangles (bh : BH) (hb : 0 < b) (hb' : b < 1)
    (hc : 0 < c) (hcb : c < b) (hq : Tendsto q atTop atTop)
    (hu : logScale q U b) (hh : logScale q H b) (hk : logScale q K c)
    (ha : ∀ᶠ n in atTop, IsCoprime (a n) (q n:ℤ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : ℕ,
      row (a n) (q n) (U n) (H n) (K n) x / q n ≤
        (q n:ℝ)^(max (2*b-1) (2*(2*b-1)-c) + ε) := by
  obtain ⟨L,hl,hd⟩ := bh
  have u := rate_nat hq hu hb
  have h := rate_nat hq hh hb
  have k := rate_nat hq hk hc
  have m : Rate q (fun n => mass (q n) (U n) (H n)) (2*b-1) :=
    ((u.mul h).div (rate_base hq)).relabel (by ring)
  have r := (rate_loss (rowConstant_subpower hl) hq).mul (m.add ((m.pow 2).div k))
  intro ε he
  have hr := r.lt_power (s:=max (2*b-1) (2*(2*b-1)-c)+ε)
    (by simpa only [Nat.cast_ofNat,zero_add] using
      (lt_add_of_pos_right (max (2*b-1) (2*(2*b-1)-c)) he))
  filter_upwards [hr,ha,k.pos,k.smaller u hcb,hu.lt hq hb',h.pos,hh.lt hq hb']
    with n h₀ ha' hk' hku hU hh' hH
  exact fun x => (row_variance hl hd ha' (Nat.cast_pos.mp hk') (Nat.cast_le.mp hku.le)
    hU.le (Nat.cast_pos.mp hh') hH.le x).trans h₀.le

theorem row_general (bh : BH) (hb : 0 < b) (hb' : b < 1) (hc : 0 < c) (hcb : c < b) :
    RowPower b c (max (2*b-1) (2*(2*b-1)-c)) :=
  fun _ _ _ _ hq hh hk ha => row_rectangles bh hb hb' hc hcb hq hh hh hk ha

/-- Throughout the denominator range of the 11/10 comparison the first
term of the row bound dominates. -/
theorem row_comparison (bh : BH) (h₁ : 7/11 ≤ b) (h₂ : b ≤ 20/31) :
    RowPower b (1-11/10*b) (2*b-1) := by
  have h := row_general (b:=b) (c:=1-11/10*b) bh
    (by linarith) (by linarith) (by linarith) (by linarith)
  rwa [max_eq_left (by linarith : 2*(2*b-1)-(1-11/10*b) ≤ 2*b-1)] at h

end BeyondBox.HyperTranslate
