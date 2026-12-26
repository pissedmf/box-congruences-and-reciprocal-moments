module

public import BeyondBox.Adaptive.Cover

/-!
# Pairs missing an eligible prime or exceeding the divisor cutoff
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

open PrimeSum Buckets
open scoped ContDiff

def regular (ε J : ℝ) (i : ℕ) :=
  present (segment (start ε J) (stop ε J)) i ∧ (i.divisors.card:ℝ) ≤ exp (10*J)

def rareError (C K W J ε : ℝ) :=
  (9*C^3+8*C)*((4*W+Thin.cost*(100/ε)*J)*exp (-3*ε*J)) + 2*margin K J ε

variable (g : Setup C X J H ε K c u r M) (h : Sides C X J A B)
    (hC : C ≤ exp J) (a : Average W) (hw : 1 ≤ W) (mt : Mertens)
include g h hC a hw

theorem Setup.first_error (he : E ⊆ segmentN ⌊A⌋₊)
    (hb : ∀ n ∈ E, exp (10*J) < (n.divisors.card:ℝ)) :
    ((region M E (segmentN ⌊B⌋₊)).card:ℝ) ≤
      X/H*((9*C^3+8*C)*(4*W*exp (-3*ε*J)) + margin K J ε) := by
  have ht := zero_lt_one.trans_le hw
  have hx := g.xp
  have hh := g.hp
  have hc := g.cp'
  refine (g.ordinary h he (by positivity) (g.high_divisors h hC a hw he hb)).trans ?_
  rw [mul_assoc (9*C^3+8*C),mul_left_comm (exp _) (4*W),← exp_add]
  have he' : (1-7*ε)*J+-9*J ≤ -3*ε*J := by nlinarith [g.jp,g.ep]
  gcongr

include mt in
omit a hw hC in
theorem Setup.second_error (he : E ⊆ segmentN ⌊A⌋₊)
    (hb : ∀ n ∈ E, ¬present (segment (start ε J) (stop ε J)) n) :
    ((region M E (segmentN ⌊B⌋₊)).card:ℝ) ≤
      X/H*((9*C^3+8*C)*(Thin.cost*(100/ε)*J*exp (-3*ε*J)) + margin K J ε) := by
  have hx := g.xp
  have hh := g.hp
  have hc := g.cp'
  have hi := g.ep
  have hj := g.jp
  have ht : E ⊆ avoid (segmentN ⌊A⌋₊) (segment (start ε J) (stop ε J)) 1 := by
    intro n hn
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨he hn,one_dvd _⟩,?_⟩
    intro p hp hd
    rw [Nat.div_one] at hd
    exact hb n hn ⟨p,hp,hd⟩
  have ha : exp (((order J:ℝ)+1)*stop ε J) ≤ A := by
    have hv : 0 ≤ stop ε J := by unfold stop; positivity
    refine le_trans ?_ (g.space.trans (le_trans ?_ h.low))
    · exact exp_le_exp.mpr (by linarith)
    exact div_le_div_of_nonneg_left hx.le (exp_pos _) (exp_le_exp.mpr (by linarith))
  have hs := (Nat.cast_le.mpr (card_le_card ht)).trans (counts mt g.depth g.upper le_rfl ha)
  have hp := cost_pos
  refine (g.ordinary h he (by unfold stop start; positivity) hs).trans_eq ?_
  have hm : exp ((1-7*ε)*J)*(Thin.cost*(start ε J/stop ε J)) =
      Thin.cost*(100/ε)*J*exp (-3*ε*J) := by
    rw [start,stop,div_eq_mul_inv _ (exp _),← exp_neg,show -3*ε*J=(1-7*ε)*J + -((1-4*ε)*J)
      by ring,exp_add]
    ring
  rw [mul_assoc (9*C^3+8*C),hm]

include mt in
theorem Setup.irregular :
    Counts (Size.box M ⌊A⌋₊ ⌊B⌋₊) (fun x => ¬regular ε J x.1)
      ((X/H)*rareError C K W J ε) := by
  have ht := Counts.project (q:=fun n => exp (10*J)<(n.divisors.card:ℝ)) (fun _ => g.first_error h hC a hw)
  have hs := Counts.project (q:=fun n => ¬present (segment (start ε J) (stop ε J)) n)
    (fun _ => g.second_error h mt)
  have he := (ht.add hs).mono (Q:=fun x => ¬regular ε J x.1) (by
    intro x _ hx
    unfold regular at hx
    exact or_iff_not_imp_right.mpr fun hn => lt_of_not_ge (fun hh => hx ⟨not_not.mp hn,hh⟩))
  convert he using 1
  unfold rareError; ring

end Thin

end BeyondBox.Pairs
