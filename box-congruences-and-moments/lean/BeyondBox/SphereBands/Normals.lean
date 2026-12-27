module

public import BeyondBox.SphereBands.Families
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.Linarith

/-!
# Uniform transversality on a compact family of real normals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands

variable {k M : ℕ} {S T : Set (Normals k M)} {ν : ℝ}

/-- Compactness gives a common coefficient margin. For the lower bound on
each row, zero out a hypothetical small row and use the same neighbourhood. -/
theorem compact_margin (hs : IsCompact S) (ht : IsOpen T) (hst : S ⊆ T)
    (hn : ∀ v ∈ T, ∀ j, v j ≠ 0) : Margin S T := by
  obtain ⟨r, hr, hs'⟩ := hs.exists_cthickening_subset_open ht hst
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  refine ⟨r/2, max 1 B, by linarith, le_max_left .., ?_⟩
  intro c hc
  constructor
  · intro j i
    have h := (norm_le_pi_norm (c j) i).trans ((norm_le_pi_norm c j).trans (hB c hc))
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_right ..)
  intro v hv
  have mem (u : Normals k M) (hu : ∀ j i, |u j i - c j i| ≤ r) : u ∈ T := by
    apply hs'
    apply Metric.mem_cthickening_of_dist_le u c r S hc
    exact (dist_pi_le_iff hr.le).mpr fun j => (dist_pi_le_iff hr.le).mpr fun i =>
      by rw [Real.dist_eq]; exact hu j i
  refine ⟨mem v (fun j i => (hv j i).trans (by linarith)), ?_⟩
  intro j
  by_contra! h
  let u := Function.update v j 0
  apply hn u (mem u ?_) j (Function.update_self ..)
  intro l i
  by_cases he : l = j
  · subst l
    rw [show u j = 0 from Function.update_self .., Pi.zero_apply]
    refine (abs_sub_le _ (v j i) _).trans ?_
    rw [zero_sub, abs_neg]
    linarith [h i, hv j i]
  rw [show u l = v l from Function.update_of_ne he ..]
  linarith [hv l i]

def gram (v : Normals k M) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ∑ l, v i l * v j l

def transverse (k M : ℕ) (ν : ℝ) : Set (Normals k M) :=
  {v | (∀ j, (∑ i, v j i ^ 2) = 1) ∧ ν^2 ≤ (gram v).det}

/-- The volume of the normalized parallelotope exceeds ν/2. -/
def chartDomain (k M : ℕ) (ν : ℝ) : Set (Normals k M) :=
  {v | (ν/2)^2 * (∏ j, ∑ i, v j i ^ 2) < (gram v).det}

theorem continuous_gram : Continuous (gram (k := k) (M := M)) := by
  apply continuous_matrix
  intro i j
  simp only [gram, Matrix.of_apply]
  fun_prop

theorem compact_transverse : IsCompact (transverse k M ν) := by
  let a : Normals k M := fun _ _ => 1
  apply (isCompact_Icc (a := -a) (b := a)).of_isClosed_subset
  · change IsClosed ({v : Normals k M | ∀ j, (∑ i, v j i ^ 2) = 1} ∩
      {v | ν^2 ≤ (gram v).det})
    apply IsClosed.inter _ (isClosed_le continuous_const continuous_gram.matrix_det)
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
  intro v hv
  have h (j i) : |v j i| ≤ 1 := by
    have h' := (single_le_sum (f := fun l => v j l ^ 2)
      (fun l _ => sq_nonneg _) (mem_univ i)).trans_eq (hv.1 j)
    exact le_of_sq_le_sq (by simpa [sq_abs] using h') zero_le_one
  exact ⟨fun j i => (abs_le.mp (h j i)).1, fun j i => (abs_le.mp (h j i)).2⟩

theorem domain_open : IsOpen (chartDomain k M ν) := by
  apply isOpen_lt _ continuous_gram.matrix_det
  fun_prop

theorem domain_nonzero (v : Normals k M) (hv : v ∈ chartDomain k M ν)
    (j : Fin k) : v j ≠ 0 := by
  intro hz
  have h : (gram v).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero j (fun i => by simp [gram, hz])
  apply (show ¬ (ν/2)^2 * (∏ l, ∑ i, v l i ^ 2) < (gram v).det by
    rw [h]
    exact not_lt.mpr (mul_nonneg (sq_nonneg _)
      (prod_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))
  exact hv

theorem transverse_margin (hν : 0 < ν) :
    Margin (transverse k M ν) (chartDomain k M ν) := by
  apply compact_margin compact_transverse domain_open _ domain_nonzero
  intro v hv
  change (ν/2)^2 * (∏ j, ∑ i, v j i ^ 2) < (gram v).det
  have h := hv.1
  simp only [h, prod_const_one, mul_one]
  exact lt_of_lt_of_le (by nlinarith [sq_pos_of_pos hν]) hv.2

def unitNormals (d : ℕ) := {v : Fin d → ℝ | ∑ i, v i ^ 2 = 1}

theorem single_transverse (d : ℕ) : single (unitNormals d) = transverse 1 d 1 := by
  ext v
  constructor
  · intro hv
    have h : (∑ i, v 0 i ^ 2) = 1 := hv
    refine ⟨fun j => by rw [Subsingleton.elim j 0]; exact h, ?_⟩
    rw [Matrix.det_fin_one, gram, Matrix.of_apply]
    simp only [← pow_two, h, one_pow]
    exact le_rfl
  exact fun hv => hv.1 0

end BeyondBox.SphereBands
