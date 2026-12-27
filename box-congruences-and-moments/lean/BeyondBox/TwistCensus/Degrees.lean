module

public import BeyondBox.TwistFrames.Colors
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Squarefree.Basic

/-!
# The linear and nonlinear factors of the actual separable cubic
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace BeyondBox.TwistCensus

variable {A B : ℤ}

/-- A polynomial Bézout certificate making the discriminant assumption
available directly in the rational normalized factorization. -/
theorem separable_branch (hd : 4*A^3+27*B^2 ≠ 0) : (branchPoly A B).Separable := by
  let a := C (A : ℚ)
  let b := C (B : ℚ)
  let d := 4 * (A : ℚ)^3 + 27 * (B : ℚ)^2
  have h : d ≠ 0 := by unfold d; exact_mod_cast hd
  have he : C d = 4 * a^3 + 27*b^2 := by norm_num [a,b,d,map_ofNat]
  have hp : derivative (branchPoly A B) = 3 * X^2 + a := by
    norm_num [branchPoly, a, map_ofNat]
  refine ⟨C d⁻¹ * (-9 * (2*a*X - 3*b)),
    C d⁻¹ * (4*a^2 + 3*X*(2*a*X-3*b)), ?_⟩
  rw [hp]
  have hu : C d⁻¹ * C d = 1 := by rw [← map_mul, inv_mul_cancel₀ h, map_one]
  rw [he] at hu
  change _ * (X^3 + a*X + b) + _ = _
  linear_combination hu

lemma degree_sum (hd : 4*A^3+27*B^2 ≠ 0) :
    ∑ f ∈ factors A B, f.natDegree = 3 := by
  have hn := (squarefree_iff_nodup_normalizedFactors (branch_ne_zero A B)).mp
    (separable_branch hd).squarefree
  unfold TwistAsymptotic.factors
  rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn,
    sum_natDegree_normalizedFactors, branch_degree]

/-- Either all factors are linear, in which case there are four branches
including infinity, or the remaining degree is accounted for by a single
irreducible factor. -/
theorem factor_cases (hd : 4*A^3+27*B^2 ≠ 0) :
    (branchCount A B = factorCount A B + 1 ∧ branchCount A B = 4) ∨
      factorCount A B + 1 = branchCount A B + 1 := by
  let U := factors A B
  let R := U.filter (fun f => f.natDegree = 1)
  let S := U.filter (fun f => ¬f.natDegree = 1)
  have hr : R.card = (finiteBranches A B).card := linear_factors_card A B
  have hc : R.card + S.card = (factors A B).card :=
    card_filter_add_card_filter_not (s := U) (fun f => f.natDegree = 1)
  have hl : ∑ f ∈ R, f.natDegree = R.card := by
    calc
      _ = ∑ _f ∈ R, 1 := sum_congr rfl fun _ h => (mem_filter.mp h).2
      _ = _ := by simp
  have hs : 2 * S.card ≤ ∑ f ∈ S, f.natDegree := by
    rw [mul_comm]
    calc
      _ = ∑ _f ∈ S, 2 := by simp
      _ ≤ _ := by
        refine sum_le_sum fun f hf => ?_
        obtain ⟨hf,he⟩ := mem_filter.mp hf
        have h := (Polynomial.mem_normalizedFactors_iff (branch_ne_zero A B)).mp
          (Multiset.mem_toFinset.mp hf)
        have hp := h.2.1.natDegree_pos_of_not_isUnit h.1.not_isUnit
        omega
  have ht : (∑ f ∈ R, f.natDegree) + ∑ f ∈ S, f.natDegree = 3 :=
    (sum_filter_add_sum_filter_not U (fun f => f.natDegree = 1) natDegree).trans (degree_sum hd)
  unfold branchCount factorCount
  by_cases h : S = ∅
  · rw [h,card_empty] at hc
    rw [h,sum_empty] at ht
    omega
  · have hp := card_pos.mpr (ne_empty_iff_nonempty.mp h)
    omega

end BeyondBox.TwistCensus
