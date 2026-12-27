module

public import BeyondBox.BranchFactors.Precision
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.Polynomial

/-!
# A uniform loss of precision on a separable p-adic polynomial chart
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter
open scoped Classical

namespace BeyondBox.BranchFactors

open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime]

def SimpleChart (P : Polynomial ℤ_[p]) : Prop :=
  ∀ x, P.eval x = 0 → P.derivative.eval x ≠ 0

theorem SimpleChart.chart {P : Polynomial ℤ_[p]} (hs : SimpleChart P) (x : ℤ_[p]) :
    ∃ d : ℕ, ∀ᶠ y in 𝓝 x, radius p d * ‖y - x‖ ≤ ‖P.eval y‖ := by
  by_cases h : P.eval x = 0
  · obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show IsRoot P x from h)
    have hq : Q.eval x ≠ 0 := by
      have h' := hs x h
      simpa [hQ,derivative_mul] using h'
    obtain ⟨d,hd⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr hq)
    refine ⟨d,?_⟩
    filter_upwards [Q.continuousAt.norm.eventually (lt_mem_nhds hd)] with y hy
    rw [hQ,eval_mul,eval_sub,eval_X,eval_C,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)
  · obtain ⟨d,hd⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr h)
    refine ⟨d,?_⟩
    filter_upwards [P.continuousAt.norm.eventually (lt_mem_nhds hd)] with y hy
    exact (mul_le_of_le_one_right (radius_pos _).le (PadicInt.norm_le_one _)).trans hy.le

theorem SimpleChart.finite_cover {P : Polynomial ℤ_[p]} (hs : SimpleChart P) :
    ∃ (d : ℕ) (S : Finset ℤ_[p]), ∀ (n : ℕ) (y : ℤ_[p]),
      ‖P.eval y‖ ≤ radius p (n+d) → ∃ x ∈ S, ‖y-x‖ ≤ radius p n := by
  choose d hd using hs.chart
  let U := fun x => {y : ℤ_[p] | radius p (d x) * ‖y - x‖ ≤ ‖P.eval y‖}
  obtain ⟨S,_,hS⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hd x)
  refine ⟨S.sup d,S,?_⟩
  intro n y hy
  obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ y))
  have h' : radius p (d x) * ‖y - x‖ ≤ ‖P.eval y‖ := h
  rw [radius_add,mul_comm] at hy
  refine ⟨x,hx,le_of_mul_le_mul_left ?_ (radius_pos (p := p) (S.sup d))⟩
  exact (mul_le_mul_of_nonneg_right (radius_mono (le_sup hx)) (norm_nonneg _)).trans
    (h'.trans hy)

end BeyondBox.BranchFactors
