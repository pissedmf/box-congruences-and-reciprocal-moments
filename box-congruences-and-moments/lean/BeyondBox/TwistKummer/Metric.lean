module

public import BoxMoments.Birational.Divisors
public import BoxMoments.Geometry.Fixed
public import BoxMoments.Vojta.Count

/-!
# Reading a reduced effective divisor at the real and finite places
-/

@[expose] public section

noncomputable section

open Finset Filter Real BoxMoments.Geometry BoxMoments.Sections BoxMoments.LocalHeights BoxMoments.Birational
open scoped Classical

namespace BeyondBox.TwistKummer.PairModel


variable {Y : FixedPair}

abbrev PointsOf (Y : FixedPair) := InteriorPoint Y.π Y.D

def arch (R : Section (PointsOf Y)) (y : PointsOf Y) := -log (R.effective.infinity y)

/-- Keep the archimedean term when dropping any set of finite places. -/
theorem finite_part (R : Section (PointsOf Y)) :
    ∃ C : ℝ, ∀ y (s : Finset ℕ), arch R y + ∑ p ∈ s, -log (R.norm p y)
      ≤ R.effective.height y + C := by
  let M : BoxMoments.Metrics.Effective R.norm := { R.effective with
    infinity := fun _ ↦ 1
    arch := ⟨1, fun _ ↦ le_rfl⟩
    positive := fun y ↦ ⟨one_pos, (R.effective.positive y).2⟩ }
  obtain ⟨C, _, hc⟩ := M.partial_height
  refine ⟨C, ?_⟩
  intro y s
  have hh := hc y s
  simp only [BoxMoments.Metrics.Effective.height, M, log_one, neg_zero, zero_add] at hh
  rw [BoxMoments.Metrics.Effective.height, arch, add_assoc]
  exact add_le_add le_rfl hh

/-- At each good prime of boundary reduction the canonical section has
positive order. Omitted bad places cost a single fixed finite sum. -/
structure Contacts (R : Section (PointsOf Y)) where
  bad : Finset ℕ
  order : ∀ y, ∀ p ∈ Y.contacts y, p ∉ bad →
    ∃ n : ℕ, 0 < n ∧ R.norm p y = ((p : ℝ)^n)⁻¹

theorem Contacts.estimate {R : Section (PointsOf Y)} (H : Contacts R) :
    ∃ C : ℝ, ∀ y, arch R y ≤ R.effective.height y - Y.count y + C := by
  obtain ⟨B, hb⟩ := finite_part R
  refine ⟨B + ∑ p ∈ H.bad, log (p : ℝ), ?_⟩
  intro y
  let T := Y.contacts y ∩ H.bad
  let S := Y.contacts y \ T
  have he : (∑ p ∈ S, log (p:ℝ)) + ∑ p ∈ T, log (p:ℝ) = Y.count y :=
    sum_sdiff (show T ⊆ Y.contacts y from inter_subset_left)
  have hb' : (∑ p ∈ T, log (p:ℝ)) ≤ ∑ p ∈ H.bad, log (p:ℝ) :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun p _ _ ↦ BoxMoments.Vojta.log_nat_nonneg p)
  have hs : (∑ p ∈ S, log (p:ℝ)) ≤ ∑ p ∈ S, -log (R.norm p y) := by
    refine sum_le_sum ?_
    intro p hp
    obtain ⟨h, h'⟩ := mem_sdiff.mp hp
    obtain ⟨n, hn, hn'⟩ := H.order y p h (fun hp ↦ h' (mem_inter.mpr ⟨h,hp⟩))
    rw [hn', log_inv, neg_neg, log_pow]
    exact le_mul_of_one_le_left (BoxMoments.Vojta.log_nat_nonneg p) (by exact_mod_cast hn)
  linarith only [he, hb', hs, hb y S]

/-- Changing the metric on K+D and changing a rational generator are
accounted for by the height machine and the rational product formula. -/
structure LogBundle (Y : FixedPair) where
  reduced : Section (PointsOf Y)
  contacts : Contacts reduced
  canonical : PointsOf Y → Frame
  logCanonical : PointsOf Y → Frame
  reads : ∀ y, total (logCanonical y) = Y.hKD y
  tensor : Equivalent (canonical + reduced.frame) logCanonical

theorem LogBundle.decomposition (K : LogBundle Y) :
    ∃ C : ℝ, ∀ y : PointsOf Y, arch K.reduced y ≤
      Y.hKD y - total (K.canonical y) - Y.count y + C := by
  obtain ⟨A, ha⟩ := K.contacts.estimate
  obtain ⟨B, _, hb⟩ := K.tensor.upper
  refine ⟨A+B, ?_⟩
  intro y
  have h := hb y
  simp only [Function.comp_apply, Pi.add_apply, map_add, Section.frame, total_effective,
    K.reads] at h
  linarith only [h, ha y]

end BeyondBox.TwistKummer.PairModel
