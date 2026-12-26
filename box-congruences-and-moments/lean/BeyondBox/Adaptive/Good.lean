module

public import BeyondBox.Adaptive.Part

/-!
# The class test and conditions on its product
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

namespace Slice

variable (l : Slice ε J)

def belongs (i j : ℕ) :=
  present l.current i ∧ present l.current j ∧
  ¬(present l.bottom i ∧ present l.bottom j)

theorem symmetric : l.belongs i j ↔ l.belongs j i := by unfold belongs; tauto

structure Good (w : ℕ) : Prop where
  pos : 0 < w
  clean : l.clean w
  bound : (w.divisors.card:ℝ) ≤ exp (20*J)
  assignments : tau l.fixed w ≤ exp (32*l.q)
  bins : ∀ j, 1.999*l.q ≤ distinct (l.bin j) w

def selected (i j : ℕ) := l.belongs i j ∧ l.Good (i*j)

theorem swap : l.selected i j ↔ l.selected j i := by
  rw [selected,selected,l.symmetric,mul_comm]

variable {l} in
theorem Good.ready (h : l.Good w) : l.Ready (l.part w) := by
  refine ⟨by rw [l.support]; exact inter_subset_left,l.simple _,?_⟩
  intro j
  rw [Size.distinct,l.support,← inter_assoc,inter_eq_left.mpr (l.bin_le j)]
  exact h.bins j

theorem combine (h : l.clean (i*j)) (hi : i ≠ 0) (hj : j ≠ 0) (x : BoxIndex) :
    distinct (l.bin x) (i*j) = distinct (l.bin x) i + distinct (l.bin x) j := by
  have hd : Disjoint (l.bin x ∩ i.primeFactors) (l.bin x ∩ j.primeFactors) := by
    apply disjoint_left.mpr
    intro p hp hp'
    apply h p (l.bin_le x (mem_inter.mp hp).1)
    rw [sq]
    exact mul_dvd_mul (Nat.dvd_of_mem_primeFactors (mem_inter.mp hp).2)
      (Nat.dvd_of_mem_primeFactors (mem_inter.mp hp').2)
  rw [Size.distinct,Nat.primeFactors_mul hi hj,inter_union_distrib_left,card_union_of_disjoint hd,
    Nat.cast_add]
  rfl

def standard (i : ℕ) :=
  tau l.fixed i ≤ exp (16*l.q) ∧ ∀ j, 0.9995*l.q ≤ distinct (l.bin j) i

theorem together (h : l.clean (i*j)) (hi : i ≠ 0) (hj : j ≠ 0)
    (ht : ((i*j).divisors.card:ℝ) ≤ exp (20*J))
    (ha : l.standard i) (hb : l.standard j) : l.Good (i*j) := by
  refine ⟨Nat.pos_of_ne_zero (mul_ne_zero hi hj),h,ht,?_,?_⟩
  · refine (tau_mul _ _ _).trans ((mul_le_mul ha.1 hb.1 (tau_nn _ _) (exp_pos _).le).trans_eq ?_)
    rw [← exp_add,show 16*l.q+16*l.q=32*l.q by ring]
  intro x
  rw [l.combine h hi hj]
  linarith [ha.2 x,hb.2 x]

end Slice

end Thin

end BeyondBox.Pairs
