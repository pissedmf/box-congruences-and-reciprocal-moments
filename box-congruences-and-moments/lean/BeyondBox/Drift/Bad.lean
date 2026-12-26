module

public import BeyondBox.Drift.Good

/-!
# A uniform error bound for the single possible exceptional residue
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Arc Endpoint Hyperbola
open Size hiding row
open scoped Topology

namespace Drift

variable {a h k : ℤ} {q d i j m n u v J : ℕ}
  {A B C L T X Y Z t z x y : ℝ}

variable {p w : ℕ × ℕ}

variable (r : Range Z C q) (ha : IsCoprime a (q:ℤ))
    (hx : 0 < X) (hy : 0 < Y) (hJ : 0 < J) (hX : X ≤ C*Z^200) (hY : Y ≤ C*Z^200)
    (hh : Split T L z)
include r ha hx hy hJ hX hY

omit ha hX hY in
include hh in
theorem expected_le (t : ℝ) (h : ℤ) :
    estimate q J T X Y t L h ≤ X*Y/q*g q*(1/J+3*z) := by
  have hi := mul_le_mul (G_le r.pos h) (samples_le hJ hh t h)
    (Nat.cast_nonneg _) (gnn _)
  unfold estimate
  refine (mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ X*Y/q/(J:ℝ)^2)).trans_eq ?_
  field_simp

omit hX hY in
include hh in
theorem observed_le (he : Z^110 < (common h q:ℝ)) (hw : 2*T/J ≤ L) (t : ℝ) :
    observed a q J T X Y t L h ≤ (X+Y)/Z^54 + X*Y/q*g q*(6*z) := by
  unfold observed
  apply exceptional r ha he hh hx hy (t-h-L) (filter_subset _ _)
  intro p hp
  obtain ⟨hp,hi⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := freeze hJ hx hy hh.top.le (mem_filter.mp hp).1
  change (h:ℝ)+frozen J T X Y p ∈ Set.Ico t (t+L) at hi
  exact ⟨by linarith [hi.1],by linarith [hi.2]⟩

def remainder (q J : ℕ) (Z X Y z : ℝ) :=
  (X+Y)/Z^54 + X*Y/q*g q*(1/J+9*z)

omit hX hY in
include hh in
theorem bad_error (he : Z^110 < (common h q:ℝ)) (hw : 2*T/J ≤ L) (t : ℝ) :
    |observed a q J T X Y t L h - estimate q J T X Y t L h| ≤
      remainder q J Z X Y z := by
  have hp := G_nn q h
  have hn : 0 ≤ estimate q J T X Y t L h := by unfold estimate; positivity
  have hm : 0 ≤ observed a q J T X Y t L h := Nat.cast_nonneg _
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hn,abs_of_nonneg hm,remainder]
  have hi := observed_le r ha hx hy hJ hh he hw t
  have hj := expected_le r hx hy hJ hh t h
  linarith only [hi,hj]

end Drift

end BeyondBox.Pairs
