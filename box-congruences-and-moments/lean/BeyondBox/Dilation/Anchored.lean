module

public import BeyondBox.Dilation.Squeeze

/-!
# The uniform rational product asymptotic on anchored rectangles
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Divisor BeyondBox.Pairs.Fourier
open scoped ContDiff Topology

namespace Dilation

variable {A B C D X δ t l q k K c u ε : ℝ} {r : ℚ} {Y i n : ℕ} {S : Finset ℕ}

variable {F : ℝ → ℝ} {L h s z : ℝ} {T : Finset (ℝ → ℝ)} {w : ℕ}

theorem margin (A B c : ℝ) (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ c*exp (A+B) - ε < c*exp (A-h+(B-h)) ∧
      c*exp (A+h+(B+h)) < c*exp (A+B) + ε := by
  have ha : ContinuousAt (fun h : ℝ => c*exp (A-h+(B-h))) 0 := by fun_prop
  have hb : ContinuousAt (fun h : ℝ => c*exp (A+h+(B+h))) 0 := by fun_prop
  have hl := ha.continuousWithinAt (s:=Set.Ioi (0:ℝ))
  have hu := hb.continuousWithinAt (s:=Set.Ioi (0:ℝ))
  have hi := hl.eventually (lt_mem_nhds (show c*exp (A+B)-ε < c*exp (A-0+(B-0)) by
    simpa using hε))
  have hj := hu.eventually (gt_mem_nhds (show c*exp (A+0+(B+0)) < c*exp (A+B)+ε by
    simpa using hε))
  have hp : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  exact (hp.and (hi.and hj)).exists

theorem anchored (m : Mertens) (a : Tail.Mean) (hδ : 0 < δ) (hl : δ ≤ 1/2)
    (hc : 0 < c) (A B : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ u,
      |mass r u c X A B - c*exp (A+B)| < ε := by
  obtain ⟨h,hh,ha,hb⟩ := margin A B c (half_pos hε)
  filter_upwards [squeeze m a hδ hl hc A B hh (show 0 < ε/8 by positivity)] with X hx
  intro r hw u
  obtain ⟨hi,hj⟩ := hx r hw u
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Half-open arcs, uniformly in the starting point and reduced fraction. -/
theorem rational (m : Mertens) (a : Tail.Mean) (hδ : 0 < δ) (hl : δ ≤ 1/2)
    (hc : 0 < c) (ha : 0 < A) (hb : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ u,
      |((tile r u c X A B).card:ℝ) / X - c*(A*B)| < ε := by
  have hh := anchored m a hδ hl hc (log A) (log B) hε
  simp only [mass,exp_add,exp_log ha,exp_log hb] at hh
  exact hh

end Dilation

end BeyondBox.Pairs
