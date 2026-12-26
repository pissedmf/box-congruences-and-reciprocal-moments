module

public import BeyondBox.Drift.Bad

/-!
# Combining the two kinds of residue and the complete mean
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

def actual (a : ℤ) (q J : ℕ) (T X Y t L : ℝ) :=
  ∑ h ∈ labels t T L, observed a q J T X Y t L h

def budget (Z C : ℝ) (J : ℕ) := (2*Z^3) * ((J:ℝ)^2*(8*C^2*Z^161))

include hh in
theorem compare (hu : Supply Z) (hw : 2*T/J ≤ L) (hs : T+L ≤ Z^3) (t : ℝ) :
    |actual a q J T X Y t L - X*Y/q/(J:ℝ)^2*model q J T t L| ≤
      budget Z C J + remainder q J Z X Y z := by
  let f := fun h => observed a q J T X Y t L h - estimate q J T X Y t L h
  let p := fun h => (common h q:ℝ) ≤ Z^110
  have hz := zero_le_one.trans r.one
  have hg := gnn q
  have hi := hh.pos
  have hr : 0 ≤ remainder q J Z X Y z := by unfold remainder; positivity
  have hc : (((labels t T L).filter p).card:ℝ) ≤ 2*Z^3 :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (labels_bound r.one hh.top.le hh.width.le hs _)
  have hk : (((labels t T L).filter (fun i => ¬p i)).card:ℝ) ≤ 1 :=
    by exact_mod_cast lone r hs t
  rw [actual,model,mul_sum,← sum_sub_distrib]
  change |∑ h ∈ labels t T L, f h| ≤ _
  rw [← sum_filter_add_sum_filter_not _ p]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact finite_error _ _ (by positivity) hc fun h he =>
      good_error r ha hx hy hJ hX hY hu (mem_filter.mp he).2 T t L
  have hb := finite_error _ f hr hk fun h he =>
    bad_error r ha hx hy hJ hh (lt_of_not_ge (mem_filter.mp he).2) hw t
  rwa [one_mul] at hb

omit ha hX hY in
include hh in
theorem model_error (t : ℝ) :
    |X*Y/q/(J:ℝ)^2*model q J T t L - X*Y/q*L| ≤
      X*Y/q*g q*(2*z+(1+T)/J) := by
  have hp : 0 ≤ X*Y/q/(J:ℝ)^2 := by positivity
  have hi := mul_le_mul_of_nonneg_left (mean r.pos hJ hh t) hp
  rw [← abs_of_nonneg hp,← abs_mul,abs_of_nonneg hp,mul_sub,← mul_assoc _ ((J:ℝ)^2),
    div_mul_cancel₀ _ (by positivity),mul_left_comm _ (g q),← mul_assoc _ ((J:ℝ)^2),
    div_mul_cancel₀ _ (by positivity),mul_left_comm,← mul_assoc _ (g q)] at hi
  exact hi

end Drift

end BeyondBox.Pairs
