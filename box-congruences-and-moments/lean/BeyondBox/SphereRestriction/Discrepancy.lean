module

public import BeyondBox.SphereRestriction.Frame

/-!
# Logarithmic row transfer and the discrepancy bound
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.SphereRestriction

open SphereBands

namespace MorseFrame

variable {R K : Type} [CommRing R] [Field K] {n e f : ℕ}
variable {L : LocalFrame R K n} (M : MorseFrame L e f)

/-- Divide complementary rows at critical sites by the pulled-back coordinate. -/
def logarithmic : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun j => if j ∈ M.sites.image M.mate then
    (M.factor (M.mate.symm j))⁻¹ • M.values j else M.values j)

lemma det_logarithmic [IsDomain R] : M.logarithmic.det = M.A.det := by
  have h : M.logarithmic.det =
      (∏ j ∈ M.sites.image M.mate, (M.factor (M.mate.symm j))⁻¹) * M.values.det := by
    apply det_shear
    · intro j hj
      simp only [matrix_row, logarithmic, ite_eq_right hj]
    · intro i hi
      exact ⟨∅, fun _ => 0, by simp, by simp only [matrix_row, logarithmic, ite_eq_left hi, sum_empty, add_zero]⟩
  rw [prod_image M.mate.injective.injOn] at h
  simp only [Equiv.symm_apply_apply, prod_inv_distrib, M.det_values] at h
  have hn : (∏ i ∈ M.sites, M.factor i) ≠ 0 := Finset.prod_ne_zero_iff.mpr M.factor_ne
  exact h.trans (inv_mul_cancel_left₀ hn _)

lemma log_at_primary (i : Fin n) (hi : i ∈ M.sites) :
    M.logarithmic i = differential L (M.p i) := by
  have hn : i ∉ M.sites.image M.mate := by
    intro h
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact M.separate j hj hi
  simp only [matrix_row, logarithmic, ite_eq_right hn, values, ite_eq_left hi]

lemma log_at_aux [IsDomain R] [IsDiscreteValuationRing R] (j : Fin n) (hj : j ∉ M.sites) : L.Auxiliary (M.logarithmic j) := by
  obtain ⟨g, hg⟩ := M.remaining j hj
  by_cases hj' : j ∈ M.sites.image M.mate
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hj'
    have hmem := mem_image_of_mem M.mate hi
    by_cases h : i ∈ M.critical
    · obtain ⟨_, _, _, _, _, _, ha, _⟩ := M.product i hi h
      obtain ⟨a, ε, hu⟩ := M.coordinate_factor ha
      refine Or.inr ⟨a, ε, fun k => ?_⟩
      simp only [matrix_row, logarithmic, values, ite_eq_left hmem, ite_eq_right hj,
        Equiv.symm_apply_apply, factor, ite_eq_left h, ha, Pi.smul_apply, smul_eq_mul, hu,
        differential, div_eq_mul_inv, mul_comm]
    · refine Or.inl ⟨g, fun k => ?_⟩
      simp only [matrix_row, logarithmic, values, ite_eq_left hmem, ite_eq_right hj,
        Equiv.symm_apply_apply, factor, ite_eq_right h, inv_one, one_smul, hg]
      rfl
  refine Or.inl ⟨g, fun k => ?_⟩
  simp only [matrix_row, logarithmic, ite_eq_right hj', values, ite_eq_right hj, hg]
  rfl

def differences : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i => if i ∈ M.sites.erase M.anchor then
    M.logarithmic i - M.logarithmic M.anchor else M.logarithmic i)

lemma diff_at_primary (i : Fin n) (hi : i ∈ M.sites.erase M.anchor) :
    L.Difference e (M.differences i) := by
  obtain ⟨hin, his⟩ := mem_erase.mp hi
  obtain ⟨g, hg⟩ := M.incident i his hin
  have h : M.differences i = differential L (L.s^e*g) := by
    have h' : M.differences i = M.logarithmic i - M.logarithmic M.anchor := by
      simp only [matrix_row, differences, ite_eq_left hi]
    rw [h', M.log_at_primary _ his, M.log_at_primary _ M.mem, ← M.differential_sub, hg]
  exact ⟨g, fun j => by rw [h]; rfl⟩

lemma diff_at_aux [IsDomain R] [IsDiscreteValuationRing R] (i : Fin n) (hi : i ∉ M.sites.erase M.anchor) :
    L.Auxiliary (M.differences i) := by
  have h : M.differences i = M.logarithmic i := by simp only [matrix_row, differences, ite_eq_right hi]
  rw [h]
  by_cases h' : i ∈ M.sites
  · rw [M.log_at_primary _ h']
    exact Or.inl ⟨M.p i, fun _ => rfl⟩
  exact M.log_at_aux i h'

/-- Wedge transfer, including equal critical values. -/
def chart [IsDomain R] [IsDiscreteValuationRing R] : LocalFrame.Chart L (M.sites.card - 1) e f where
  A := M.differences
  rows := M.sites.erase M.anchor
  count := card_erase_of_mem M.mem
  diff := M.diff_at_primary
  aux := M.diff_at_aux
  u := M.jacUnit
  jac := (det_differences M.logarithmic (M.sites.erase M.anchor) M.anchor (notMem_erase _ _)).trans
    (M.det_logarithmic.trans M.jacobian)

theorem order [IsDomain R] [IsDiscreteValuationRing R] : (M.sites.card - 1) * e ≤ f + 1 := M.chart.order

theorem discrepancy [IsDomain R] [IsDiscreteValuationRing R] : (M.sites.card - 2) * e ≤ f := by
  have hw : DifferentialWitness (M.sites.card-1) e f :=
    ⟨R, K, inferInstance, inferInstance, inferInstance, n, L, ⟨M.chart⟩⟩
  simpa only [Nat.sub_sub] using local_discrepancy (fun _ => hw)

end MorseFrame

end BeyondBox.SphereRestriction
