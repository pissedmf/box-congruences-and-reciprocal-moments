module

public import BeyondBox.Adaptive.Cutoffs

/-!
# A bound for the total rejected mass in a rectangle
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

def remainder (C K W J ε : ℝ) (n : ℕ) :=
  (rareError C K W J ε + rareError C K W J ε) + n*classError C K W J ε

namespace Partition
variable (l : Partition ε J n)

def kept (i j : ℕ) := ∃ a, (l.band a).selected i j

theorem symmetric : l.kept i j ↔ l.kept j i :=
  exists_congr fun _ => Slice.swap _

theorem single {a b : Fin n} (ha : (l.band a).selected i j) (hb : (l.band b).selected i j) :
    a = b := l.unique _ _ _ _ ha.1 hb.1

end Partition

variable (g : Setup C X J H ε K c u r M) (h : Sides C X J A B)
    (hC : C ≤ exp J) (a : Average W) (hw : 1 ≤ W) (mt : Mertens)
include g h hC a hw

include mt in
theorem Setup.total (l : Partition ε J n) (hm : Distributed (coeff C) X H J ε M) :
    Counts (Size.box M ⌊A⌋₊ ⌊B⌋₊) (fun x => ¬l.kept x.1 x.2)
      ((X/H)*remainder C K W J ε n) := by
  have he := (g.irregular h hC a hw mt).add (g.irregular h.switch hC a hw mt).flip
  have ha := he.add (Counts.union (R:=fun i => localMiss (l.band i))
    (fun i => g.rejected h hC a hw mt (l.band i) hm))
  rw [Fintype.card_fin] at ha
  rw [remainder,mul_add,mul_add,mul_left_comm (X/H) (n:ℝ)]
  apply ha.mono
  rintro ⟨i,j⟩ _ hn
  by_cases hi : regular ε J i
  · by_cases hj : regular ε J j
    · obtain ⟨a,hh⟩ := l.cover i j hi hj
      exact Or.inr ⟨a,regular_bound hi hj,hh,fun h => hn ⟨a,hh,h⟩⟩
    exact Or.inl (Or.inr hj)
  exact Or.inl (Or.inl hi)

end Thin

end BeyondBox.Pairs
