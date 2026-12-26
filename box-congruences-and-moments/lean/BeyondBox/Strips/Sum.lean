module

public import BeyondBox.Adaptive.Vanishing

/-!
# A symmetric sum over retained factorizations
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

open BeyondBox.Pairs.Dilation (coord)
open BeyondBox.Pairs.Fourier

variable {a x y z η : ℝ} {f g : ℝ → ℝ} {l : Partition ε J n}

namespace Partition

variable (l) (M)

def total (v : ℕ → ℕ → ℝ) :=
  ∑ w ∈ M, ∑ i ∈ w.divisors, if l.kept i (w/i) then v i (w/i) else 0

def potential (f : ℝ → ℝ) (x : ℝ) := l.total M fun i _ => f (x+log i)

theorem plus (v w : ℕ → ℕ → ℝ) :
    l.total M (fun i j => v i j + w i j) = l.total M v + l.total M w := by
  simp only [total,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split <;> simp

theorem minus (v w : ℕ → ℕ → ℝ) :
    l.total M (fun i j => v i j - w i j) = l.total M v - l.total M w := by
  simp only [total,← sum_sub_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split <;> simp

theorem exchange (v : ℕ → ℕ → ℝ) :
    l.total M (fun i j => v j i) = l.total M v := by
  apply sum_congr rfl
  intro w _
  let f (i j : ℕ) := if l.kept i j then v i j else 0
  have hh : ∑ i ∈ w.divisors, f (w/i) i = ∑ i ∈ w.divisors, f i (w/i) := by
    rw [← Nat.sum_divisorsAntidiagonal f,← Nat.sum_divisorsAntidiagonal' f]
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro i _
  dsimp [f]
  rw [l.symmetric]

theorem shift (f : ℝ → ℝ) (x y : ℝ) :
    l.potential M f (x+y) - l.potential M f x =
      l.potential M (fun t => f (t+y)-f t) x := by
  unfold potential
  rw [← minus]
  simp only [add_right_comm x y]

theorem decompose (f : ℝ → ℝ) (x : ℝ) :
    (l.potential M f x : ℂ) = ∑ a, ∑ w ∈ (l.band a).goodSet M,
      (l.band a).trace w (fun y => (f y:ℂ)) x := by
  simp only [potential,total,Slice.goodSet,Slice.trace,Slice.choices,Complex.ofReal_sum]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp only [Finset.ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hi).1
  have eq (a : Fin n) : (l.band a).selected i (w/i) ↔
      (l.band a).Good w ∧ (l.band a).belongs i (w/i) := by rw [Slice.selected,he,and_comm]
  by_cases h : l.kept i (w/i)
  · rw [ite_eq_left h]
    obtain ⟨a,ha⟩ := h
    rw [sum_eq_single a]
    · rw [ite_eq_left ((eq a).mp ha).1,ite_eq_left ((eq a).mp ha).2]
    · intro b _ hb
      exact ite_eq_right_iff.mpr fun hg =>
        ite_eq_right (fun hh => hb (l.single ((eq b).mpr ⟨hg,hh⟩) ha))
    simp
  rw [ite_eq_right h,Complex.ofReal_zero]
  exact (sum_eq_zero fun a _ => ite_eq_right_iff.mpr fun hg =>
    ite_eq_right (fun hh => h ⟨a,(eq a).mpr ⟨hg,hh⟩⟩)).symm
end Partition

end Thin

end BeyondBox.Pairs
