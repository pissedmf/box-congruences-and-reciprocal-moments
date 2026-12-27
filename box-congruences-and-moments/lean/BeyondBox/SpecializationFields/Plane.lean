module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Projective rigidity for two-dimensional linear maps
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

abbrev Plane (K : Type*) := K × K

variable {K : Type*} [Field K]

def wedge (u v : Plane K) : K := u.1 * v.2 - u.2 * v.1

@[simp] lemma wedge_self (u : Plane K) : wedge u u = 0 := by
  unfold wedge
  ring

@[simp] lemma wedge_zero (u : Plane K) : wedge u 0 = 0 := by simp [wedge]

lemma wedge_swap (u v : Plane K) : wedge u v = -wedge v u := by
  unfold wedge
  ring

lemma wedge_smul (u v : Plane K) (t : K) : wedge u (t • v) = t * wedge u v := by
  simp only [wedge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma wedge_add (u v w : Plane K) : wedge u (v + w) = wedge u v + wedge u w := by
  simp only [wedge, Prod.fst_add, Prod.snd_add]
  ring

theorem proportional {u v : Plane K} (hu : u ≠ 0) (h : wedge u v = 0) :
    ∃ t : K, v = t • u := by
  unfold wedge at h
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := fun he => hu (Prod.ext hx he)
    have hv : v.1 = 0 := by
      rw [hx, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left hy
    refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
    · simp [hx, hv]
    · simp [hy]
  · refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
    · simp [hx]
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      simpa [mul_comm] using sub_eq_zero.mp h

theorem wedge_trans {u v w : Plane K} (hv : v ≠ 0)
    (hu : wedge u v = 0) (hw : wedge v w = 0) : wedge u w = 0 := by
  obtain ⟨t, rfl⟩ := proportional hv hw
  rw [wedge_smul, hu, mul_zero]

theorem basis_identity (u v z : Plane K) :
    wedge u v • z = wedge z v • u + wedge u z • v := by
  ext <;> simp [wedge] <;> ring

private theorem polar_identity (M N : Plane K ≃ₗ[K] Plane K) (u v z : Plane K)
    (hu : wedge (M u) (N u) = 0) (hv : wedge (M v) (N v) = 0) :
    wedge u v ^ 2 * wedge (M z) (N z) =
      wedge z v * wedge u z * (wedge (M u) (N v) + wedge (M v) (N u)) := by
  have aux (a b : K) (x y x' y' : Plane K) :
      wedge (a • x + b • y) (a • x' + b • y') =
      a ^ 2 * wedge x x' + b ^ 2 * wedge y y' +
        a * b * (wedge x y' + wedge y x') := by
    simp [wedge]
    ring
  have scale (t : K) (x y : Plane K) :
      t ^ 2 * wedge x y = wedge (t • x) (t • y) := by
    simp [wedge]
    ring
  rw [scale, ← map_smul, ← map_smul, basis_identity u v z,
    map_add, map_add, map_smul, map_smul, map_smul, map_smul, aux,
    hu, hv, mul_zero, mul_zero, zero_add, zero_add]

/-- Three distinct projective arguments determine a projective transformation. -/
theorem three_point_rigidity (M N : Plane K ≃ₗ[K] Plane K) {u v w : Plane K}
    (huv : wedge u v ≠ 0) (huw : wedge u w ≠ 0) (hwv : wedge w v ≠ 0)
    (hu : wedge (M u) (N u) = 0) (hv : wedge (M v) (N v) = 0)
    (hw : wedge (M w) (N w) = 0) (z : Plane K) : wedge (M z) (N z) = 0 := by
  have ha := polar_identity M N u v w hu hv
  rw [hw, mul_zero] at ha
  have hz := (mul_eq_zero.mp ha.symm).resolve_left (mul_ne_zero hwv huw)
  have hb := polar_identity M N u v z hu hv
  rw [hz, mul_zero] at hb
  exact (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ huv)

end BeyondBox.SpecializationFields
