module

public import BeyondBox.Adaptive.Intervals

/-!
# The uniform divisor estimate for a translated family of bins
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

open Divisor BeyondBox.Pairs.Fourier

variable {f : ℝ → ℂ}

namespace Slice

variable (l : Slice ε J)

def bucket (mt : Mertens) : Buckets BoxIndex :=
  ⟨l.bin,fun _ _ hp => (mem_segment.mp hp).1,l.separate,
   fun j => by linarith [(abs_le.mp (l.exact_width mt j)).1,l.big]⟩

theorem total (mt : Mertens) : (l.bucket mt).totalMass ≤ 10000*l.q := by
  have hh := sum_le_sum (s:=univ) (fun j _ => sub_le_iff_le_add'.mp
    ((abs_le.mp (l.exact_width mt j)).2))
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at hh
  change ∑ j, mass (l.bin j) ≤ _
  push_cast at hh
  linarith [l.big]

theorem large_exp : 2 < exp l.q := by linarith [l.big,add_one_le_exp l.q]

theorem admissible (mt : Mertens) (n : BoxIndex → ℕ) (hn : ∀ j, 1.999*l.q ≤ n j) :
    ((l.bucket mt).model n).Admissible l.q := by
  refine ⟨hn,?_⟩
  intro j z hl hu
  have he : exp l.q ≤ l.lo j :=
    le_trans (exp_le_exp.mpr (le_add_of_nonneg_left l.positive)) (l.low j)
  have hw := (l.accurate mt j).uniform
    (le_trans (show 1 ≤ |z| * exp (l.q*level j) by linarith [l.large_exp])
      (mul_le_mul_of_nonneg_left (l.large_low j) (abs_nonneg _)))
    (hu.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
  have hp : 0 ≤ allowance := by unfold allowance; positivity
  rw [transform,abs_div,abs_of_pos ((l.bucket mt).pos j),div_le_iff₀ ((l.bucket mt).pos j)]
  change |oscillate (l.bin j) z| ≤ allowance * mass (l.bin j)
  exact hw.trans (le_trans (show 17*2+3 ≤ allowance * (l.q-2) by
    unfold allowance; linarith [l.big]) (mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (l.exact_width mt j)).1]) hp))

def Ready (m : ℕ) :=
  m.primeFactors ⊆ l.movable ∧ Squarefree m ∧ ∀ j, 1.999*l.q ≤ distinct (l.bin j) m

theorem smooth (mt : Mertens) (b : ℝ) (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε J} (l : Slice ε J) (S : Finset ℕ), (∀ m ∈ S, l.Ready m) →
      ∑ m ∈ S, score (translate f b) m / m ≤ K * exp (9920*l.q) := by
  obtain ⟨K,hK,hs⟩ := Experiment.smoothing b hc hd
  refine ⟨K,hK,?_⟩
  intro ε J l S he
  have hm := (l.bucket mt).weighted (s:=S) b hc hd.continuous
    (fun m hm => ⟨fun p hp => l.which ((he m hm).1 hp),(he m hm).2.1⟩)
    (show 0 ≤ K * exp (-10080*l.q) by positivity)
    (fun m hm => hs l.q l.large_exp _ (l.admissible mt _ (he m hm).2.2))
  refine hm.trans ?_
  rw [mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [l.total mt])) hK.le

end Slice

end Thin

end BeyondBox.Pairs
