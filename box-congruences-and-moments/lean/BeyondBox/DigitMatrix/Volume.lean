module

public import BeyondBox.DigitMatrix.ProfileCount
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Volume bounds for all profiles
-/

@[expose] public section

noncomputable section

open Finset Module MeasureTheory
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {m J : ℕ}

private def parallelepiped (b : Fin m → Fin m → ℝ) (w : Fin m → ℝ) :=
  {ξ : Fin m → ℝ | ∀ i, |b i ⬝ᵥ ξ| ≤ w i}

/-- Jacobian and side lengths of a box in independent linear coordinates. -/
private theorem box_volume (b : Fin m → Fin m → ℝ) (hb : LinearIndependent ℝ b)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    volume (parallelepiped b w) =
      ENNReal.ofReal (|(Matrix.of b).det⁻¹| * ∏ i, (2 * w i)) := by
  let A := Matrix.of b
  have hA : A.det ≠ 0 := Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_row hb)
  have he : parallelepiped b w = A.mulVecLin ⁻¹' Set.Icc (-w) w := by
    ext ξ
    change (∀ i, |b i ⬝ᵥ ξ| ≤ w i) ↔ -w ≤ A.mulVecLin ξ ∧ A.mulVecLin ξ ≤ w
    simp only [Pi.le_def, Pi.neg_apply, abs_le, forall_and]
    rfl
  rw [he, ← Measure.map_apply (LinearMap.continuous_on_pi A.mulVecLin).measurable
    measurableSet_Icc, Real.map_matrix_volume_pi_eq_smul_volume_pi hA, smul_apply,
    smul_eq_mul, Real.volume_Icc_pi, ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (by norm_num) (hw i))]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [Pi.neg_apply, sub_neg_eq_add, two_mul]

def jacobian (b : Fin m → Fin m → ℝ) (B : ℝ) :=
  |(Matrix.of b).det⁻¹| * (4 * Real.exp B)^m

private theorem jacobian_nonneg (b : Fin m → Fin m → ℝ) (B : ℝ) :
    0 ≤ jacobian b B := by unfold jacobian; positivity

private theorem box_cost (b : Fin m → Fin m → ℝ) (hb : LinearIndependent ℝ b)
    (B : ℝ) (t : Fin m → ℕ) :
    volume (parallelepiped b (fun i => 2 * Real.exp B * Real.exp (B * (t i : ℝ)))) =
      ENNReal.ofReal (jacobian b B * Real.exp (B * ((∑ i, t i : ℕ) : ℝ))) := by
  rw [box_volume b hb _ (fun _ => by positivity)]
  have hs (i : Fin m) : 2 * (2 * Real.exp B * Real.exp (B * (t i : ℝ))) =
      4 * Real.exp B * Real.exp (B * (t i : ℝ)) := by ring
  simp_rw [hs]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum,
    ← mul_sum, ← Nat.cast_sum, ← mul_assoc]
  rfl

/-- An explicit constant independent of the profile and its number of levels. -/
def volumeConstant (S : Finset (Fin m → ℝ)) (B : ℝ) := ∑ b ∈ matrices S, jacobian b B

/-- Strong form of the profile bound in extended nonnegative reals, valid
even for lists of spaces that are not realized. -/
theorem profile_volume_le (S : Finset (Fin m → ℝ)) {B R : ℝ} (hB : 0 ≤ B)
    (hR : R ≤ Real.exp (B * (J + 1 : ℝ))) (p : Fin J → Submodule ℝ (Fin m → ℝ)) :
    volume {ξ : Fin m → ℝ | (∀ i, |ξ i| ≤ 2 * R) ∧ profile S B ξ = p} ≤
      ENNReal.ofReal (volumeConstant S B *
        Real.exp (B * ((∑ j, (m - finrank ℝ (p j)) : ℕ) : ℝ))) := by
  let Q := ∑ j, (m - finrank ℝ (p j))
  let T := (matrices S).filter (fun b => LinearIndependent ℝ b ∧ ∑ i, delay (active b p) i = Q)
  let A (b : Fin m → Fin m → ℝ) := parallelepiped b
    (fun i => 2 * Real.exp B * Real.exp (B * (delay (active b p) i : ℝ)))
  have hcover : {ξ : Fin m → ℝ | (∀ i, |ξ i| ≤ 2 * R) ∧ profile S B ξ = p} ⊆
      ⋃ b ∈ T, A b := by
    intro ξ hξ
    obtain ⟨hξ, hp⟩ := hξ
    have he := profile_cover S hB hR ξ hξ
    dsimp only at he
    rw [hp] at he
    obtain ⟨b, hrow, hb, hQ, hw⟩ := he
    exact Set.mem_iUnion₂.mpr ⟨b, mem_filter.mpr ⟨hrow, hb, hQ⟩, hw⟩
  apply le_trans (measure_mono hcover)
  apply le_trans (measure_biUnion_finset_le T A)
  unfold volumeConstant
  rw [sum_mul, ENNReal.ofReal_sum_of_nonneg
    (fun b _ => mul_nonneg (jacobian_nonneg b B) (Real.exp_pos _).le)]
  have hsub : T ⊆ matrices S := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  apply sum_le_sum
  intro b hb
  obtain ⟨-, hli, he⟩ := mem_filter.mp hb
  unfold A
  rw [box_cost b hli, he]

/-- The number of profile choices is polynomial in the number of levels,
and their individual volumes pay only the accumulated codimension. -/
theorem profile_volume (S : Finset (Fin m → ℝ)) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (J : ℕ) (R : ℝ), 0 < R → R ≤ Real.exp (B * (J + 1 : ℝ)) →
      ∃ ps : Finset (Fin J → Submodule ℝ (Fin m → ℝ)),
        (ps.card : ℝ) ≤ K * (1 + J : ℝ)^m ∧ (∀ ξ, profile S B ξ ∈ ps) ∧
        ∀ p ∈ ps, volume.real {ξ : Fin m → ℝ | (∀ i, |ξ i| ≤ 2 * R) ∧ profile S B ξ = p} ≤
          K * Real.exp (B * ((∑ j, (m - finrank ℝ (p j)) : ℕ) : ℝ)) := by
  let K := 1 + ((matrices S).card : ℝ) + volumeConstant S B
  have hc : 0 ≤ volumeConstant S B := sum_nonneg fun b _ => jacobian_nonneg b B
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K, hk, fun J R _ hR => ⟨profiles S J, ?_, profile_mem S hB, ?_⟩⟩
  · have h := (Nat.cast_le (α := ℝ)).mpr (profiles_card S J)
    push_cast at h
    rw [add_comm (J : ℝ)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (by positivity))
  intro p _
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  apply le_trans (profile_volume_le S hB hR p)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (by unfold K; linarith [Nat.cast_nonneg (α := ℝ) (matrices S).card]) (Real.exp_pos _).le)

end BeyondBox.DigitMatrix
