module

public import BeyondBox.BranchFactors.SimpleRoot
public import BeyondBox.BranchFactors.LocalMass

/-!
# Uniform good-prime depth bounds from the affine simple reductions
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Real Polynomial
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure (ℤ_[p] × ℤ_[p])) [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ]

theorem SimpleReduction.mass {P : Polynomial ℤ_[p]} (h : SimpleReduction P)
    (vertical : Bool) (n : ℕ) :
    μ.real (tube P vertical (n+1)) ≤ P.natDegree * radius p (n+1) := by
  let S := P.roots.toFinset
  let U := fun x : ℤ_[p] => reducePair p (n+1) ⁻¹'
    (unitLine ((PadicInt.toZModPow (n+1)) x) vertical : Set _)
  have ht : tube P vertical (n+1) ⊆ ⋃ x ∈ S, U x := by
    rintro _ ⟨u,t,rfl,ht⟩
    obtain ⟨x,hx,he⟩ := (h.depth_iff n t).mp ht
    exact Set.mem_iUnion₂.mpr ⟨x,hx,member_line vertical u he⟩
  have hu : ∀ x, μ.real (U x) ≤ radius p (n+1) := by
    intro x
    unfold U
    rw [projective_mass,atLeast,radius_real]
    exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
  have hc : S.card ≤ P.natDegree := P.roots.toFinset_card_le.trans P.card_roots'
  refine ((measureReal_mono ht (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le S U)).trans ?_
  refine (sum_le_sum (s := S) (fun x _ => hu x)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (radius_pos _).le

/-- The two charts suffice for a uniform bound, with no need to account
for their overlap. The extra 1 includes depth zero. -/
theorem LocalForm.simple_mass (A : LocalForm p) (h : ∀ v, SimpleReduction (A.P v))
    {r : ℕ} (hr : ∀ v, (A.P v).natDegree ≤ r) (k : ℕ) :
    μ.real (A.depth k) ≤ (1+2*(r:ℝ)) * (p:ℝ)^(-(k:ℝ)) := by
  cases k with
  | zero =>
    have ht : μ.real (A.depth 0) ≤ 1 := by
      simp
    simpa using ht.trans (show (1:ℝ) ≤ 1+2*(r:ℝ) from le_add_of_nonneg_right (by positivity))
  | succ n =>
    rw [← radius_real]
    refine ((measureReal_mono (A.depth_cover _) (measure_ne_top μ _)).trans (measureReal_union_le _ _)).trans ?_
    refine (add_le_add ((h false).mass μ false n) ((h true).mass μ true n)).trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (radius_pos _).le
    have h₁ : ((A.P false).natDegree:ℝ) ≤ r := by exact_mod_cast hr false
    have h₂ : ((A.P true).natDegree:ℝ) ≤ r := by exact_mod_cast hr true
    linarith

end BeyondBox.BranchFactors
