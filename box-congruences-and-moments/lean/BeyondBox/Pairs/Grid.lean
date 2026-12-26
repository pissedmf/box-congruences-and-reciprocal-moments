module

public import BeyondBox.Pairs.Tail

/-!
# Symmetric Riemann sums as finite trigonometric polynomials
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter MeasureTheory
open scoped Topology

namespace Fourier

open Octet

def integrand (W : ℝ → ℂ) (x t : ℝ) :=
  W t * wave (t*x) + W (-t) * wave ((-t)*x)

def node (i : ℕ) : ℤ := (i:ℤ)+1

def nodes (n : ℕ) :=
  ((Finset.range n).image node) ∪ ((Finset.range n).image (fun i => -node i))

def weights (W : ℝ → ℂ) (P : ℝ) (k : ℤ) := P⁻¹ • W (k / P)

variable {n : ℕ} {Q C : ℝ} {W : ℝ → ℂ}

theorem limited (hq : 0 < Q) (k : ℤ) (h : k ∈ nodes n) :
    |(k:ℝ)| ≤ n/Q * Q := by
  rw [div_mul_cancel₀ _ hq.ne']
  have hh (i) (hi : i ∈ Finset.range n) : |(node i:ℝ)| ≤ n := by
    rw [node,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_of_nonneg (by positivity)]
    exact_mod_cast mem_range.mp hi
  rcases mem_union.mp h with hp|hm
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact hh i hi
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    rw [Int.cast_neg,abs_neg]
    exact hh i hi

theorem control (h : ∀ t, ‖W t‖ ≤ C*|t|) {P : ℝ} (hp : 0 < P) (k : ℤ) :
    ‖weights W P k‖ ≤ C * |(k:ℝ)| / P^2 := by
  rw [weights,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h _) (by positivity : 0 ≤ P⁻¹)).trans_eq ?_
  rw [abs_div,abs_of_pos hp]
  field_simp

theorem evaluate (W : ℝ → ℂ) (x Q : ℝ) (n : ℕ) :
    poly (nodes n) (weights W (n/Q)) (x/(n/Q)) = quad (integrand W x) Q n := by
  have hi : Function.Injective node := by intro i j h; unfold node at h; omega
  have hj : Function.Injective (fun i => -node i) := neg_injective.comp hi
  have hd : Disjoint ((Finset.range n).image node)
      ((Finset.range n).image (fun i => -node i)) := by
    apply disjoint_left.mpr
    intro z hz hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨j,_,he⟩ := mem_image.mp hn
    unfold node at he
    omega
  rw [poly,nodes,sum_union hd,sum_image hi.injOn,sum_image hj.injOn,← sum_add_distrib,quad]
  refine sum_congr rfl fun i _ => ?_
  have he (k : ℤ) : (k:ℝ)/(n/Q) = k*(Q/n) := by rw [div_eq_mul_inv,inv_div]
  have hf (k : ℤ) : (k:ℝ)*(x/(n/Q)) = (k*(Q/n))*x := by
    rw [div_eq_mul_inv,inv_div]; ring
  simp only [weights,inv_div,he,hf]
  simp only [integrand,Int.cast_neg,neg_mul,node,
    Int.cast_add,Int.cast_natCast,Int.cast_one,smul_add,smul_mul_assoc]

end Fourier

end BeyondBox.Pairs
