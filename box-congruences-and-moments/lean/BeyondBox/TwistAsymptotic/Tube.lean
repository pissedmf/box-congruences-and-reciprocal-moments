module

public import BeyondBox.TwistAsymptotic.Scale
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# A uniform neighbourhood in the proposed real density
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- The quantity denoted by Z in the volume diagnostic. -/
def heightZ (A B t u v : ℝ) : ℝ :=
  v * (t ^ 3 + A * t * (u ^ 2 * v) ^ 2 + B * (u ^ 2 * v) ^ 3)

/-- Positive u and v, and each term of the maximum at most one.
Here `c` is the positive square root of the auxiliary constant. -/
def proposedRegion (A B α c : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.1 ∧ 0 < p.2.2 ∧
    let Z := heightZ A B p.1 p.2.1 p.2.2
    0 < Z ∧ Z ≤ 1 ∧ |p.1| ≤ Z ^ (1 / 4 + 2 * α) ∧
    p.2.1 ^ 2 * p.2.2 ≤ Z ^ (1 / 4 + 2 * α) ∧ p.2.1 ≤ c * Z ^ (4 * α)}

private theorem center_exists (A B : ℝ) : ∃ x : ℝ, heightZ A B x 1 1 = 3 / 8 := by
  let M := |A| + |B| + 2
  have hm : 2 ≤ M := by unfold M; linarith [abs_nonneg A, abs_nonneg B]
  have hk : |B| + 2 ≤ M ^ 2 + A := by
    have : |A| + |B| + 2 = M := rfl
    nlinarith [sq_nonneg (M - 1), neg_le_abs A]
  have hpos : 0 ≤ (M - 1) * (M ^ 2 + A) :=
    mul_nonneg (by linarith) (by linarith [abs_nonneg B])
  let f := fun x : ℝ => x ^ 3 + A * x + B
  have h : (3 / 8 : ℝ) ∈ Icc (f (-M)) (f M) := by
    unfold f
    constructor <;> nlinarith [le_abs_self B, neg_le_abs B]
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -M ≤ M by linarith) hf.continuousOn h
  exact ⟨x, by simpa [heightZ, f] using hx⟩

/-- At scale r the variables are `t = r x`, `u = r² s`, `v = z/r³`.
The quartic value is independent of r. -/
theorem heightZ_invariant (A B x s z r : ℝ) (hr : r ≠ 0) :
    heightZ A B (r * x) (r ^ 2 * s) (z / r ^ 3) = heightZ A B x s z := by
  unfold heightZ
  field_simp

theorem tube_exists (A B : ℝ) {α c : ℝ} (hα : 0 ≤ α) (hc : 0 < c) :
    ∃ x₀ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ x s z r : ℝ, x ∈ Ioo x₀ (x₀ + δ) → s ∈ Ioo 1 (1 + δ) →
        z ∈ Ioo 1 (1 + δ) → r ∈ Ioo 0 δ →
        (r * x, r ^ 2 * s, z / r ^ 3) ∈ proposedRegion A B α c := by
  obtain ⟨x₀, hx₀⟩ := center_exists A B
  let Z := fun p : ℝ × ℝ × ℝ × ℝ => heightZ A B p.1 p.2.1 p.2.2.1
  let F := fun p => Z p ^ (1 / 4 + 2 * α)
  let H := fun p => c * Z p ^ (4 * α)
  let a : ℝ × ℝ × ℝ × ℝ := (x₀, 1, 1, 0)
  have ha : Z a = 3 / 8 := hx₀
  have hZ : Continuous Z := by unfold Z heightZ; fun_prop
  have hF : Continuous F :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / 4 + 2 * α)).comp hZ
  have hH : Continuous H :=
    continuous_const.mul ((Real.continuous_rpow_const (by positivity : 0 ≤ 4 * α)).comp hZ)
  have hF0 : 0 < F a := by unfold F; rw [ha]; positivity
  have hH0 : 0 < H a := by unfold H; rw [ha]; positivity
  have h₁ : IsOpen {p : ℝ × ℝ × ℝ × ℝ | 1 / 4 < Z p} := isOpen_lt continuous_const hZ
  have h₂ : IsOpen {p : ℝ × ℝ × ℝ × ℝ | Z p < 1 / 2} := isOpen_lt hZ continuous_const
  have h₃ : IsOpen {p : ℝ × ℝ × ℝ × ℝ | |p.2.2.2 * p.1| < F p} := isOpen_lt (by fun_prop) hF
  have h₄ : IsOpen {p : ℝ × ℝ × ℝ × ℝ | p.2.2.2 * p.2.1 ^ 2 * p.2.2.1 < F p} := isOpen_lt (by fun_prop) hF
  have h₅ : IsOpen {p : ℝ × ℝ × ℝ × ℝ | p.2.2.2 ^ 2 * p.2.1 < H p} := isOpen_lt (by fun_prop) hH
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp
    (h₁.inter (h₂.inter (h₃.inter (h₄.inter h₅)))) a
    ⟨by change 1 / 4 < Z a; linarith, by change Z a < 1 / 2; linarith,
     by simpa [a] using hF0, by simpa [a] using hF0, by simpa [a] using hH0⟩
  let δ := min ε 1
  refine ⟨x₀, δ, lt_min hε one_pos, min_le_right _ _, ?_⟩
  intro x s z r hx hs hz hr
  have hlt (v t : ℝ) (h : v ∈ Ioo t (t + δ)) : |v - t| < ε := by
    rw [abs_of_pos (sub_pos.mpr h.1)]
    linarith [h.2, show δ ≤ ε from min_le_left _ _]
  have hp : (x, s, z, r) ∈ Metric.ball a ε := by
    rw [Metric.mem_ball]
    simp only [a, Prod.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨hlt _ _ hx, hlt _ _ hs, hlt _ _ hz, hlt _ _ (by simpa using hr)⟩
  obtain ⟨h₁', h₂', h₃', h₄', h₅'⟩ := hb hp
  have hr' : 0 < r := hr.1
  have hs' : 0 < s := lt_trans one_pos hs.1
  have hz' : 0 < z := lt_trans one_pos hz.1
  have hlow : 1 / 4 < heightZ A B x s z := h₁'
  have hhigh : heightZ A B x s z < 1 / 2 := h₂'
  simp only [proposedRegion, Set.mem_ofPred_eq]
  refine ⟨by positivity, by positivity, ?_⟩
  have he : (r ^ 2 * s) ^ 2 * (z / r ^ 3) = r * s ^ 2 * z := by
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    ring
  rw [heightZ_invariant _ _ _ _ _ _ hr'.ne', he]
  exact ⟨by linarith, by linarith, le_of_lt h₃', le_of_lt h₄', le_of_lt h₅'⟩

end BeyondBox.TwistAsymptotic
