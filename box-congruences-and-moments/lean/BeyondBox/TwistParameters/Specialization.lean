module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# Independence after specialization
-/

@[expose] public section

noncomputable section

open Finset Real Filter Topology Matrix
open scoped Classical

namespace BeyondBox.TwistParameters

variable {I V : Type*} {l : Filter V} {h : V → ℝ}

/-- A bounded error in an entry disappears after normalization. -/
lemma entry_limit {a B : ℝ} {f : V → ℝ} (ht : Tendsto h l atTop)
    (he : ∀ᶠ v in l, |f v - h v * a| ≤ B) :
    Tendsto (fun v => f v / h v) l (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (B/ε)),
    ht.eventually (eventually_gt_atTop 0), he] with v hv hp hvb
  rw [Real.dist_eq, div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have h' := (div_lt_iff₀ hε).mp hv
  exact hvb.trans_lt (by linarith)

/-- Polarize the degree and canonical height identities. The entries are
scaled by four, which does not affect nonsingularity. -/
lemma polarization {m n p u v w H B : ℝ}
    (hu : |2*u-m*H| ≤ B) (hv : |2*v-n*H| ≤ B) (hw : |2*w-p*H| ≤ B) :
    |2*(w-u-v) - H*(p-m-n)| ≤ 3*B := by
  rw [abs_le] at *
  constructor <;> linarith

variable [Fintype I] [DecidableEq I]

/-- The degree pairing can be rational. Its nonsingularity and bounded
entrywise errors suffice, with no bound on the coefficients of a possible
relation. Any torsion combination has zero pairing with every member. -/
theorem specialize (A : Matrix I I ℝ) (ha : A.det ≠ 0)
    (M : V → Matrix I I ℝ) (relation : V → (I → ℤ) → Prop)
    (ht : Tendsto h l atTop)
    (hb : ∀ i j, ∃ B : ℝ, ∀ᶠ v in l, |M v i j - h v * A i j| ≤ B)
    (hr : ∀ᶠ v in l, ∀ z, relation v z →
      ∀ i, ∑ j, M v i j * (z j : ℝ) = 0) :
    ∀ᶠ v in l, ∀ z, relation v z → z = 0 := by
  let N (v : V) := fun i j => M v i j / h v
  have hn : Tendsto N l (𝓝 (fun i j => A i j)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    obtain ⟨B, he⟩ := hb i j
    exact entry_limit ht he
  have hc : Continuous (fun f : I → I → ℝ => Matrix.of f) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hd : Tendsto (fun v => (Matrix.of (N v)).det) l (𝓝 A.det) :=
    (hc.matrix_det.tendsto _).comp hn
  have hz : ∀ᶠ v in l, (Matrix.of (N v)).det ≠ 0 :=
    hd.eventually (eventually_ne_nhds ha)
  filter_upwards [hz, hr] with v hv hrel
  intro z he
  have hzero : (Matrix.of (N v)).mulVec (fun i => (z i : ℝ)) = 0 := by
    ext i
    change ∑ j, (M v i j / h v) * (z j : ℝ) = 0
    simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
    rw [← sum_mul, hrel z he i, zero_mul]
  have hz' := Matrix.mulVec_injective_of_det_ne_zero hv
    (hzero.trans (Matrix.mulVec_zero _).symm)
  ext i
  have hu : (z i : ℝ) = 0 := congrFun hz' i
  exact Int.cast_eq_zero.mp hu

end BeyondBox.TwistParameters
