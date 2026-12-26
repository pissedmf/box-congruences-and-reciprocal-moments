module

public import BeyondBox.Endpoint.Convergent

/-!
# Adjacent determinant and exact error parameters
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

namespace CF

variable {b : ℚ}

theorem start (h : Irrational α) : Link α (α.convergent 0) (α.convergent 1) := by
  let r : ℚ := (tail α).convergent 0
  have hp : 0 < r.num := positive (next h).1 (next h).2.le _
  have he : (r.num:ℝ) = ⌊tail α⌋ := by rw [show r = _ from convergent_zero _,Rat.num_intCast]
  have hd : (r.den:ℝ) = 1 := by rw [show r = _ from convergent_zero _,Rat.den_intCast,Nat.cast_one]
  have hl := cap (next h).2.le
  change Link α (⌊α⌋:ℚ) (step α r)
  constructor
  · rw [Rat.den_intCast]; exact (step α r).den_pos
  · intro hα
    have ha := cap hα
    rw [Rat.num_intCast,← Int.cast_lt (R:=ℝ),numerator α hp,hd,he]
    nlinarith
  · rw [Rat.den_intCast,Rat.num_intCast,Nat.cast_one,denominator α hp,numerator α hp,hd]
    ring_nf
    simp
  refine ⟨Int.fract (tail α),Int.fract_pos.mpr ((next h).1.ne_int _),Int.fract_lt_one _,?_⟩
  rw [Rat.den_intCast,Rat.num_intCast,Nat.cast_one,denominator α hp,numerator α hp,hd,he,
    mul_one,Int.floor_add_fract,← Int.self_sub_floor]
  linarith only [equation h]

theorem Link.move (h : Irrational α) (hr : 0 < r.num) (hb : 0 < b.num)
    (e : Link (tail α) r b) : Link α (step α r) (step α b) := by
  have hi : (r.num:ℝ) < b.num := by exact_mod_cast e.greater (next h).2.le
  constructor
  · rw [← Nat.cast_le (α:=ℝ),denominator α hr,denominator α hb]
    exact hi.le
  · intro hα
    have ha := cap hα
    rw [← Int.cast_lt (R:=ℝ),numerator α hr,numerator α hb]
    nlinarith [Nat.cast_le (α:=ℝ) |>.mpr e.grow]
  · rw [numerator α hr,numerator α hb,denominator α hr,denominator α hb]
    convert (abs_neg ((b.num:ℝ)*r.den - (r.num:ℝ)*b.den)).trans e.det using 2
    ring
  obtain ⟨θ,hθ,ht,he⟩ := e.mix
  refine ⟨θ,hθ,ht,?_⟩
  rw [numerator α hr,numerator α hb,denominator α hr,denominator α hb,← he,← mul_assoc,equation h]
  linarith only [congrArg (fun z : ℝ => (⌊α⌋:ℝ)*z) he]

theorem adjacent (h : Irrational α) (n : ℕ) :
    Link α (α.convergent n) (α.convergent (n+1)) := by
  induction n generalizing α with
  | zero => exact start h
  | succ n ih =>
    have ht := next h
    exact (ih ht.1).move h (positive ht.1 ht.2.le _) (positive ht.1 ht.2.le _)

theorem increase (h : Irrational α) (n : ℕ) :
    (α.convergent (n+1)).den < (α.convergent (n+1+1)).den := by
  have ht := next h
  change (step α ((tail α).convergent n)).den < (step α ((tail α).convergent (n+1))).den
  rw [← Nat.cast_lt (α:=ℝ),denominator α (positive ht.1 ht.2.le _),
    denominator α (positive ht.1 ht.2.le _)]
  exact_mod_cast (adjacent ht.1 n).greater ht.2.le

theorem tends (h : Irrational α) : Tendsto (Real.convergent α) atTop high := by
  rw [high,tendsto_comap_iff,← tendsto_add_atTop_iff_nat 1]
  exact (strictMono_nat_of_lt_succ (increase h)).tendsto_atTop

end CF

end Endpoint

end BeyondBox.Pairs
