module

public import BeyondBox.Adaptive.Coordinate

/-!
# A quantitative error for one class in any allowed rectangle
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

def classError (C K W J ε : ℝ) :=
  squareError (coeff C) J + 2*(9999*oneError C K W J ε)

def localMiss (l : Slice ε J) (x : Pair) :=
  ((x.1*x.2).divisors.card:ℝ) ≤ exp (20*J) ∧ l.belongs x.1 x.2 ∧ ¬l.Good (x.1*x.2)

variable (g : Setup C X J H ε K c u r M) (h : Sides C X J A B)
    (hC : C ≤ exp J) (a : Average W) (hw : 1 ≤ W) (mt : Mertens) (l : Slice ε J)
include g h l

include hC a hw mt in
theorem Setup.rejected (hm : Distributed (coeff C) X H J ε M) :
    Counts (Size.box M ⌊A⌋₊ ⌊B⌋₊) (localMiss l) ((X/H)*classError C K W J ε) := by
  have hs : Counts (Size.box M ⌊A⌋₊ ⌊B⌋₊)
      (fun x => ((x.1*x.2).divisors.card:ℝ) ≤ exp (20*J) ∧ ¬l.clean (x.1*x.2))
      ((X/H)*squareError (coeff C) J) := by
    intro L hs hl
    refine l.reject mt g.big g.ep (by linarith [g.small]) (coeff_pos g.cp').le g.xp.le g.hp hm ?_
    intro x hx
    obtain ⟨ha,hb,hw⟩ := mem_box.mp (hs hx)
    exact ⟨hw,(hl _ hx).1,(hl _ hx).2,ha.1,hb.1⟩
  have ha := g.atypical h hC a hw mt l
  have hb := (g.atypical h.switch hC a hw mt l).flip
  have he := hs.add (ha.add hb)
  rw [classError,mul_add,show X/H*(2*(9999*oneError C K W J ε)) =
    X/H*(9999*oneError C K W J ε) + X/H*(9999*oneError C K W J ε) by ring]
  apply he.mono
  rintro ⟨i,j⟩ hx ⟨ht,hb,hn⟩
  obtain ⟨hi,hj,_⟩ := mem_box.mp hx
  by_cases hh : l.clean (i*j)
  · right
    by_cases h₁ : l.standard i
    · right
      exact ⟨by change ((j*i).divisors.card:ℝ) ≤ _; rw [mul_comm]; exact ht,
        l.symmetric.mp hb,fun h₂ => hn (l.together hh (by omega) (by omega) ht h₁ h₂)⟩
    exact Or.inl ⟨ht,hb,h₁⟩
  exact Or.inl ⟨ht,hh⟩

omit g h l in
theorem regular_bound (hi : regular ε J i) (hj : regular ε J j) :
    ((i*j).divisors.card:ℝ) ≤ exp (20*J) := by
  have hh := tau_mul ∅ i j
  simp only [tau_empty] at hh
  refine hh.trans ((mul_le_mul hi.2 hj.2 (by positivity) (by positivity)).trans_eq ?_)
  rw [← exp_add,show 10*J+10*J=20*J by ring]

end Thin

end BeyondBox.Pairs
