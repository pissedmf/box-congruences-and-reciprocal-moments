module

public import BeyondBox.SphereBands.Principal
public import BeyondBox.SphereBands.Gap

/-!
# Uniform comparison of the continuous residual generators on compact charts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands


variable {d k M t : ℕ} {m : Measurement d M} {X : Fin t → Fin d → ℤ}
    {w : Parameters k M} {R : ℝ} {p₀ : Fin t}

/-- A local equation common to every incidence generator factors out of
their maximum. The norm on the real finite product is the supremum norm. -/
theorem maximum_factor {a : ℝ} (ha : 0 < a) (f : Fin t × Fin k → ℝ)
    (h : ∀ j, normalizedDifference m R X w p₀ j = |f j| * a) :
    projectedGap m R X w p₀ = ‖f‖ * a := by
  apply le_antisymm
  · apply max'_le
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mul_nonneg (norm_nonneg _) ha.le
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    rw [h, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm f i) ha.le
  have hn : 0 ≤ projectedGap m R X w p₀ := le_max' _ _ (mem_insert_self ..)
  apply (le_div_iff₀ ha).mp
  apply (pi_norm_le_iff_of_nonneg (div_nonneg hn ha.le)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply (le_div_iff₀ ha).mpr
  rw [← h]
  exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))

/-- Compact part of a real chart of a log resolution. The residual
incidence generators have no common zero, including on the exceptional
divisor. All orders and spherical rows are fixed on the chart. -/
structure CompactChart (k t : ℕ) where
  dim : ℕ
  domain : Set (Fin dim → ℝ)
  compact : IsCompact domain
  n : ℕ
  e : Fin n → ℕ
  f : Fin n → ℕ
  radius : (Fin dim → ℝ) → Fin n → ℝ
  small : ∀ p ∈ domain, ∀ i, radius p i ≤ 1
  raw : ∀ i, e i ≠ 0 → ∃ (R K : Type) (_ : CommRing R) (_ : IsDomain R)
    (_ : Field K) (o : ℕ) (L : LocalFrame R K o),
    Nonempty (LocalFrame.Sites L k (t-1) (e i) (f i))
  residual : (Fin dim → ℝ) → Fin t × Fin k → ℝ
  factor : (Fin dim → ℝ) → ℝ
  residual_cont : ContinuousOn residual domain
  section_cont : ContinuousOn factor domain
  free : ∀ p ∈ domain, residual p ≠ 0
  positive : ∀ p ∈ domain, 0 < factor p

namespace CompactChart

variable (D : CompactChart k t)

def Bounded (C : ℝ) : Prop :=
  ∀ p ∈ D.domain, |Real.log ‖D.residual p‖| ≤ C ∧ |Real.log (D.factor p)| ≤ C

theorem uniform : ∃ B : ℝ, D.Bounded B := by
  have hU := D.residual_cont.norm.log (fun p hp => norm_ne_zero_iff.mpr (D.free p hp))
  have hV := D.section_cont.log (fun p hp => (D.positive p hp).ne')
  obtain ⟨A, ha⟩ := D.compact.exists_bound_of_continuousOn hU
  obtain ⟨B, hb⟩ := D.compact.exists_bound_of_continuousOn hV
  refine ⟨max A B, ?_⟩
  intro p hp
  have hu := ha p hp
  have hv := hb p hp
  rw [Real.norm_eq_abs] at hu hv
  exact ⟨hu.trans (le_max_left ..), hv.trans (le_max_right ..)⟩

theorem unit_bounds {a C : ℝ} (ha : 0 < a) (h : |Real.log a| ≤ C) :
    Real.exp (-C) ≤ a ∧ a ≤ Real.exp C := by
  rw [abs_le] at h
  exact ⟨(Real.le_log_iff_exp_le ha).mp h.1, (Real.log_le_iff_le_exp ha).mp h.2⟩

end CompactChart

structure Atlas (k t : ℕ) where
  size : ℕ
  chart : Fin size → CompactChart k t

/-- The entire real chart family has a common bound. The chosen lower
bound C includes fixed errors from representatives of the global heights. -/
theorem Atlas.uniform (D : Atlas k t) (C : ℝ) :
    ∃ B : ℝ, C ≤ B ∧ ∀ i, (D.chart i).Bounded B := by
  choose A ha using fun i => (D.chart i).uniform
  obtain ⟨B, hb⟩ := (Set.finite_range A).bddAbove
  refine ⟨max C B, le_max_left .., ?_⟩
  intro i p hp
  have hi : A i ≤ max C B := (hb (Set.mem_range_self i)).trans (le_max_right ..)
  exact ⟨(ha i p hp).1.trans hi, (ha i p hp).2.trans hi⟩

end BeyondBox.SphereBands
