module

public import BeyondBox.Thin.Summed

/-!
# Room for the ordinary-integer estimates after a prime move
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

variable {i' j' : ℕ}

theorem segment_le (he : exp V ≤ Y) : segment U V ⊆ primesTo Y := by
  intro p h
  obtain ⟨hp,_,hb⟩ := mem_segment.mp h
  have ht : (p:ℝ) < exp V := (log_lt_iff_lt_exp (by exact_mod_cast hp.pos)).mp hb
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor (ht.le.trans he)⟩,hp⟩

theorem interval_ratio (m : Mertens) (hu : 20 ≤ U) (hw : U ≤ W) :
    exp (-mass (segment U W)) ≤ exp 2 * (U/W) := by
  have hp : 0 < U := by linarith
  have hv := hp.trans_le hw
  have hh := (abs_le.mp (accuracy m hu hw).start).1
  have he : exp (-mass (segment U W)) ≤ exp (2+(log U-log W)) := exp_le_exp.mpr (by linarith)
  rwa [exp_add,exp_sub,exp_log hp,exp_log hv] at he

structure RoomFor (J Y V : ℝ) : Prop where
  big : 2 ≤ Y
  high : log Y ≤ 2*exp J
  free : exp V ≤ Y

variable (g : Setup C X J H ε K c u r M) (h : Sides C X J A B)
include g h

theorem Setup.room_for (hc : C ≤ exp J) (hp : 1 ≤ P) (hp' : P ≤ exp (stop ε J)) :
    RoomFor J (A/P) (stop ε J) := by
  have hx := g.xp
  have hC := g.cp'
  have ha := g.ap h
  have hh := zero_lt_one.trans_le hp
  have hj := g.jp
  have hv : 20 ≤ stop ε J := g.lo.trans g.upper
  have hi : 2*stop ε J + J ≤ log X := by
    nlinarith [g.room,g.big]
  have ht : exp (stop ε J) ≤ A/P := by
    rw [le_div_iff₀ hh]
    refine (mul_le_mul_of_nonneg_left hp' (exp_pos _).le).trans (le_trans ?_ h.low)
    rw [le_div_iff₀ (exp_pos _),← exp_add,← exp_add,← le_log_iff_exp_le hx]
    linarith
  refine ⟨(show 2 ≤ exp (stop ε J) by linarith [add_one_le_exp (stop ε J)]).trans ht,?_,ht⟩
  have h₀ : 5*J ≤ log X := by nlinarith [g.room,g.big]
  refine (log_le_log (by positivity) ((div_le_self ha.le hp).trans h.high)).trans ?_
  rw [log_mul (by positivity) (by positivity),log_mul g.cp'.ne' hx.ne',log_exp,g.time]
  linarith [(log_le_iff_le_exp g.cp').mpr hc]

theorem Setup.room_original (hc : C ≤ exp J) : RoomFor J A (stop ε J) := by
  have ht := g.room_for h hc (P:=1) le_rfl (one_le_exp (by linarith [g.lo,g.upper]))
  rwa [div_one] at ht

end Thin

end BeyondBox.Pairs
