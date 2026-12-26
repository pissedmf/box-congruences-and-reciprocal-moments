module

public import BeyondBox.Sieve.Split

/-!
# Counting statistics needed in each coordinate and in the product
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Sieve PrimeBins ArithmeticFunction
open scoped ContDiff

namespace Size

variable {q δ C : ℝ}

variable {w m u v : ℕ} {W : Finset ℕ}

def distinct (S : Finset ℕ) (w : ℕ) : ℝ := (S ∩ w.primeFactors).card

structure Typical (q : ℝ) (u : ℕ) : Prop where
  total : (cardFactors u:ℝ) ≤ 10000.5*q
  medium : 9997.5*q ≤ distinct (Size.medium q) u
  bins : ∀ j, 0.9995*q ≤ distinct (primes q j) u

structure Keep (q : ℝ) (w : ℕ) : Prop where
  nz : w ≠ 0
  clean : Size.clean q w
  total : (cardFactors w:ℝ) ≤ 20001*q
  medium : 19995*q ≤ distinct (Size.medium q) w
  bins : ∀ j, 1.999*q ≤ distinct (primes q j) w

theorem distinct_mul (h : clean q (u*v)) (hu : u ≠ 0) (hv : v ≠ 0)
    {S : Finset ℕ} (hs : S ⊆ medium q) :
    distinct S (u*v) = distinct S u + distinct S v := by
  have hd : Disjoint (S ∩ u.primeFactors) (S ∩ v.primeFactors) := by
    apply disjoint_left.mpr
    intro p hp hp'
    apply h p (hs (mem_inter.mp hp).1)
    rw [sq]
    exact mul_dvd_mul (Nat.dvd_of_mem_primeFactors (mem_inter.mp hp).2)
      (Nat.dvd_of_mem_primeFactors (mem_inter.mp hp').2)
  rw [distinct,Nat.primeFactors_mul hu hv,inter_union_distrib_left,card_union_of_disjoint hd,
    Nat.cast_add]
  rfl

theorem keep_of_typical (hq : 0 ≤ q) (hu : u ≠ 0) (hv : v ≠ 0) (h : clean q (u*v))
    (hx : Typical q u) (hy : Typical q v) : Keep q (u*v) := by
  refine ⟨mul_ne_zero hu hv,h,?_,?_,?_⟩
  · rw [cardFactors_mul hu hv,Nat.cast_add]
    linarith [hx.total,hy.total]
  · rw [distinct_mul h hu hv (Subset.refl _)]
    linarith [hx.medium,hy.medium]
  intro j
  rw [distinct_mul h hu hv (covers hq j)]
  linarith [hx.bins j,hy.bins j]

theorem Keep.normal (h : Keep q w) (hq : 0 ≤ q) : normal q (part q w) := by
  refine ⟨simple _ _,by rw [support]; exact inter_subset_left,?_⟩
  rw [support]
  have ho := congrArg (Nat.cast : ℕ → ℝ) (outside q h.nz)
  rw [Nat.cast_add] at ho
  linarith [h.total,Nat.cast_nonneg (α := ℝ) (cardFactors (w / part q w))]

theorem Keep.good (h : Keep q w) (hq : 0 < q) : Divisor.Good q w (part q w) := by
  refine ⟨⟨fun p hp => which hq ((h.normal hq.le).2.1 hp),simple _ _,?_⟩,
    whole _ _,h.clean.coprime h.nz,?_⟩
  · intro j
    rw [support,← inter_assoc,inter_eq_left.mpr (covers hq.le j)]
    exact h.bins j
  have ho := congrArg (Nat.cast : ℕ → ℝ) (outside q h.nz)
  rw [Nat.cast_add] at ho
  have hm := h.medium
  unfold distinct at hm
  linarith [h.total]

end Size

end BeyondBox.Pairs
