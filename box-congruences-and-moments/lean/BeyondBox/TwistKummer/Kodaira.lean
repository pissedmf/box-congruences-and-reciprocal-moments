module

public import BeyondBox.TwistKummer.Metric

/-!
# From effective integral multiples to the canonical lower bound
-/

@[expose] public section

noncomputable section

open Finset Filter Real BoxMoments.Geometry BoxMoments.Sections BoxMoments.LocalHeights
open scoped Classical

namespace BeyondBox.TwistKummer.PairModel


variable {Y : FixedPair}

/-- A section of an integral multiple of K+ηA on its complement of
zeros. The requirement for all positive rational η is the geometric
consequence of BDPP and Kodaira's lemma. -/
structure Kodaira (K : LogBundle Y) where
  ample : PointsOf Y → Frame
  reads : ∀ y, total (ample y) = Y.hA y
  effective : ∀ η : ℚ, 0 < η → ∃ n m : ℕ, 0 < n ∧ (m:ℝ) = η * (n:ℝ) ∧
    ∃ U : Set (PointsOf Y), U ∈ Y.datum.generic ∧
      Nonempty (Below (0 : U → Frame) (fun y ↦
        (n:ℝ) • K.canonical y.val + (m:ℝ) • ample y.val))

theorem Kodaira.lower {K : LogBundle Y} (H : Kodaira K) (η : ℚ) (he : 0 < η) :
    ∃ C : ℝ, ∀ᶠ y in Y.datum.generic,
      -(η:ℝ) * Y.hA y - C ≤ total (K.canonical y) := by
  obtain ⟨n, m, hn, hm, U, hu, ⟨S⟩⟩ := H.effective η he
  obtain ⟨C, _, hc⟩ := S.upper
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨C / n, ?_⟩
  filter_upwards [hu] with y hy
  have h := hc ⟨y,hy⟩
  simp only [Function.comp_apply, Pi.zero_apply, map_zero, map_add,
    map_smul, smul_eq_mul, hm] at h
  change -(η:ℝ) * Y.hA y - C / n ≤ total (K.canonical y)
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_sub, mul_div_cancel₀ _ hn'.ne']
  linarith only [h, congrArg (fun t : ℝ ↦ (η:ℝ) * n * t) (H.reads y)]

end BeyondBox.TwistKummer.PairModel
