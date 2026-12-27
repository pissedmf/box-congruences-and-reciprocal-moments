module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The signed energy of a moving family of complex discrepancies
-/

@[expose] public section

noncomputable section

open Finset Filter Asymptotics
open scoped Classical

namespace BeyondBox.Frontiers

open scoped Topology

open scoped ComplexConjugate

variable {X ι : Type*} {l : Filter ι}

def mean (s : Finset X) (z : X → ℂ) := (∑ i ∈ s, z i) / (s.card:ℂ)

def diagonal (s : Finset X) (z : X → ℂ) : ℝ := ∑ i ∈ s, ‖z i‖^2

/-- Ordered off-diagonal terms retain their phases. -/
def cross (s : Finset X) (z : X → ℂ) := ∑ p ∈ s.offDiag, z p.1 * conj (z p.2)

theorem energy (s : Finset X) (z : X → ℂ) :
    ((‖∑ i ∈ s, z i‖^2:ℝ):ℂ) = (diagonal s z:ℂ) + cross s z := by
  have h₁ : (∑ i ∈ s, z i) * conj (∑ i ∈ s, z i) =
      ∑ p ∈ s ×ˢ s, z p.1 * conj (z p.2) := by
    rw [map_sum,sum_mul,sum_product]
    simp only [mul_sum]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h₁
  rw [h₁,← diag_union_offDiag,sum_union (disjoint_diag_offDiag _),sum_diag,cross,diagonal]
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

theorem cross_real (s : Finset X) (z : X → ℂ) : (cross s z).im = 0 := by
  have h := congrArg Complex.im (energy s z)
  simpa only [Complex.add_im,Complex.ofReal_im,zero_add] using h.symm

theorem mean_square (s : Finset X) (z : X → ℂ) :
    ‖mean s z‖^2 = diagonal s z / (s.card:ℝ)^2 + (cross s z).re / (s.card:ℝ)^2 := by
  have h := congrArg Complex.re (energy s z)
  simp only [Complex.add_re,Complex.ofReal_re] at h
  rw [mean,norm_div,div_pow,Complex.norm_natCast,h,add_div]

/-- The identity with the complex off-diagonal sum itself, including the empty family. -/
theorem signed_identity (s : Finset X) (z : X → ℂ) :
    ((‖mean s z‖^2:ℝ):ℂ) =
      (diagonal s z:ℂ)/(s.card:ℂ)^2 + cross s z/(s.card:ℂ)^2 := by
  have h : (((cross s z).re:ℝ):ℂ) = cross s z := by
    apply Complex.ext
    · rfl
    exact (cross_real s z).symm
  rw [mean_square,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_natCast,h]

variable (S : ι → Finset X) (z : ι → X → ℂ)

/-- Only an upper bound on the signed real sum is assumed. The summands are not
replaced by their absolute values. -/
theorem mean_tendsto_zero {U : ι → ℝ}
    (hd : Tendsto (fun i => diagonal (S i) (z i) / ((S i).card:ℝ)^2) l (𝓝 0))
    (hu : U =o[l] (fun i => ((S i).card:ℝ)^2))
    (hc : ∀ᶠ i in l, (cross (S i) (z i)).re ≤ U i) :
    Tendsto (fun i => mean (S i) (z i)) l (𝓝 0) := by
  have hh := hd.add hu.tendsto_div_nhds_zero
  rw [zero_add] at hh
  have hs : Tendsto (fun i => ‖mean (S i) (z i)‖^2) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => sq_nonneg _) ?_ hh
    filter_upwards [hc] with i hi
    rw [mean_square]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hi (sq_nonneg _))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

end BeyondBox.Frontiers
