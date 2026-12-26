module

public import BeyondBox.Thin.Room

/-!
# Properties preserved when removing the first eligible prime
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

def loss (W q : ℝ) := 4*W*exp 3*decay q

theorem loss_nn (hw : 1 ≤ W) (q : ℝ) : 0 ≤ loss W q := by
  have := zero_le_one.trans hw
  unfold loss decay; positivity

variable (g : Setup C X J H ε K c u r M) (h : Sides C X J A B)
    (hC : C ≤ exp J) (hZ : Z ≤ stop ε J)
    (a : Average W) (hw : 1 ≤ W) (mt : Mertens)
include g h hC hZ a hw mt

theorem Setup.few (ht' : ∀ p ∈ T, Z ≤ log p)
    (hY : ∀ P, 1 ≤ P → P ≤ exp Z → T ⊆ primesTo (A/P))
    (hq : 0 ≤ q) (hm : q-2 ≤ mass T) :
    RareAfter A (start ε J) Z (loss W q) (fun n => distinct T n < 0.9995*q) := by
  intro i hi E he hb
  let U := start ε J
  have hu : 0 < U := by unfold U; linarith [g.lo]
  have hh : 1 ≤ exp (U+i) := one_le_exp (by positivity)
  have hr := g.room_for h hC hh (exp_le_exp.mpr (hi.trans hZ))
  have hv : U ≤ U+i := le_add_of_nonneg_right (by positivity)
  have hs := segment_le (U:=U) ((exp_le_exp.mpr (hi.trans hZ)).trans hr.free)
  have hT := hY _ hh (exp_le_exp.mpr hi)
  have hd : Disjoint (segment U (U+i)) T := disjoint_left.mpr (by
    intro p h₁ h₂
    exact (mem_segment.mp h₁).2.2.not_ge (le_trans hi (ht' p h₂)))
  have hp := zero_lt_one.trans_le hw
  have hl (n) (hn : n ∈ E) : ¬present (segment U (U+i)) n ∧ distinct T n < 0.9995*q := by
    obtain ⟨ha,p,hp',hd⟩ := hb _ hn
    have hn' : 0 < n := (mem_Icc.mp (he hn)).1
    have ht : T ∩ n.primeFactors ⊆ T ∩ (n*p).primeFactors := by
      rw [Nat.primeFactors_mul hn'.ne' (mem_segment.mp hp').1.ne_zero]
      exact fun _ ht => mem_inter.mpr ⟨(mem_inter.mp ht).1,
        mem_union_left _ (mem_inter.mp ht).2⟩
    exact ⟨ha,lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ht)) hd⟩
  have hy : 0 < A/exp (U+i) := by linarith [hr.big]
  refine (a.few hp hr.big hs hT hd hq hm he hl).trans (mul_le_mul_of_nonneg_left ?_ hy.le)
  refine (mul_le_mul_of_nonneg_left (interval_ratio mt g.lo hv)
    (by unfold decay; positivity : 0 ≤ W*exp 1*decay q)).trans ?_
  unfold loss ratio
  have hr' : 0 < start ε J := by linarith [g.lo]
  rw [show exp 3=exp 1*exp 2 by rw [← exp_add]; norm_num]
  nlinarith only [show 0 ≤ W*exp 1*decay q*(exp 2*(start ε J/(start ε J+i))) by
    unfold decay; positivity]

end Thin

end BeyondBox.Pairs
