module

public import BeyondBox.DivisorTransfer.Scale

/-!
# The centered estimate on every translated rectangle
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

/-- The uniform bound needed on all whole subrectangles. -/
def Uniform (f : ZMod q → ℝ) (D Z : ℝ) : Prop :=
  ∀ x y : ZMod q, ∀ X Y : ℕ,
    |rect f x y X Y| ≤ D*(1+Z*√((X:ℝ)*Y/q))

theorem short_bound (hv : Variation (weight a) B) (hb : 0 ≤ B)
    (hm : CenteredMoment a r L) (hr : 0 < r) (hl : 1 ≤ L)
    (hX : X ≤ q) (hY : Y ≤ q) (x y : ZMod q) :
    |rect (weight a) x y X Y| ≤ (4*B+2*L) * (1+scale q r * √((X:ℝ)*Y/q)) := by
  let s := √((X:ℝ)*Y/q)
  let z := scale q r
  have hz : 1 ≤ z := scale_one q r
  have hs : 0 ≤ s := sqrt_nonneg _
  have he : (X:ℝ)*Y/q = s^2 := (sq_sqrt (by positivity)).symm
  have hz' : 0 < z := by linarith
  have hl' : 0 < L := by linarith
  change _ ≤ (4*B+2*L)*(1+z*s)
  rcases le_or_gt s z with h | h
  · refine (hv.bound x y X Y).trans ?_
    rw [he]
    exact mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
  have hs' : 0 < s := hz'.trans h
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hlm : 1 ≤ (X:ℝ)*Y/q := by rw [he]; nlinarith
  have eq : (X:ℝ)*Y = q*s^2 := by rw [←he, mul_div_cancel₀ _ hq.ne']
  have hρ : (z/s)*((X:ℝ)*Y/q) = z*s := by rw [he]; field_simp

  by_contra! hbad
  have H := nearby (x:=x) (y:=y) hm hX hY hlm (by positivity : 0 ≤ z/s)
    ((div_lt_one hs').mpr h) (by positivity : 0 ≤ 2*L*(z*s))
  apply (overshoot (show z^(2*r+2) = (q:ℝ) from scale_pow _ _) hr hq hs' eq hl).not_ge
  rw [he] at H
  refine H ?_
  intro i j hi hj
  have hmove := hv.translate hb x y hi hj
  rw [hρ] at hmove
  linarith only [hbad,hmove,hl]

theorem rectangle_bound (ha : IsUnit a) (hv : Variation (weight a) B) (hb : 0 ≤ B)
    (hm : CenteredMoment a r L) (hr : 0 < r) (hl : 1 ≤ L) :
    Uniform (weight a) (4*B+2*L) (scale q r) := by
  intro x y X Y
  rw [short_rect ha]
  refine (short_bound hv hb hm hr hl (Nat.mod_lt X (NeZero.pos q)).le
    (Nat.mod_lt Y (NeZero.pos q)).le x y).trans ?_
  have hL : 0 < L := by linarith
  have hZ := scale_one q r
  gcongr
  · exact Nat.mod_le _ _
  · exact Nat.mod_le _ _

end BeyondBox.DivisorTransfer
