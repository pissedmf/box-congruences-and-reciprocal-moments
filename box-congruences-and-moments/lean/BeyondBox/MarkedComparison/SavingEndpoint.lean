module

public import BeyondBox.MarkedComparison.Numeric

/-!
# A uniform scale version of the marked comparison
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {ι κ γ β τ : Type*} [Fintype ι] [Fintype κ] [Fintype β]
  {S : Search κ} {Ω : Finset (κ → ℕ)}

theorem total_budget {E : τ → ℝ} {T : Finset τ} {P X J R : ℝ}
    (hJ : 1 ≤ J) (hP : 0 < P) (hX : 0 ≤ X)
    (hT : (T.card : ℝ) ≤ J) (hE : ∀ u ∈ T, E u ≤ 12 * X * J^5 / P)
    (hR : R ≤ 3 * X * J^2 / P) :
    (∑ u ∈ T, E u) + R ≤ 15 * X * J^6 / P := by
  have hj : 0 < J := by linarith
  have hu : (∑ u ∈ T, E u) ≤ J * (12 * X * J^5 / P) := by
    refine (sum_le_sum hE).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hT (by positivity)
  have hv : J^2 ≤ J^6 := pow_le_pow_right₀ hJ (by norm_num)
  have hw : R ≤ 3 * X * J^6 / P := hR.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by positivity)) hP.le)
  exact (add_le_add hu hw).trans_eq (by ring)

/-- Taking P at least J^6 times the desired saving gives the quantitative
version of the marked comparison, for primary or reserve tags. -/
theorem marked_saving (A : Atlas S Ω ι γ β τ) {X w w₀ : ℕ} {s : ℤ} {P J R : ℝ}
    (hΩ : ∀ x ∈ Ω, (∏ i, x i) ∈ Icc 1 X)
    (hw : A.above w₀) (hw₀ : 1 ≤ w₀) (hwX : w₀ ≤ X)
    (hs : 0 < s.natAbs) (hsw : s.natAbs ≤ w)
    (hδ : displacement w (X*s.natAbs) ≤ 1/2)
    (I : ∀ u, ((A.cut u).chart (fun _ h => (mem_Icc.mp (hΩ _ h)).1)).Inputs s X w)
    (H : Scale X w s (Fintype.card κ) P J) (hp : P^2 ≤ w₀)
    (hT : (A.index.card : ℝ) ≤ J) (hI : ∀ u ∈ A.index, Chart.Bounds (I u) P J)
    (hR : 0 < R) (hPR : J^6 * R ≤ P) :
    ∑ b, |∑ x : ↥Ω, (mangoldt s (∏ i, x.val i) - integerWeight s (∏ i, x.val i)) *
      A.K x.val b| ≤ 15 * X / R := by
  have h := success_comparison A hΩ H.hP hw hw₀ hwX hs hsw hδ I
  have hx := total_budget H.hJ H.hP (Nat.cast_nonneg X) hT
    (fun u hu => (hI u hu).cost_le (A.label u).separated H) (H.repeat hp)
  refine h.trans (hx.trans ?_)
  rw [div_le_div_iff₀ H.hP hR, mul_assoc (15 * (X : ℝ))]
  exact mul_le_mul_of_nonneg_left hPR (by positivity)

end BeyondBox.MarkedComparison
