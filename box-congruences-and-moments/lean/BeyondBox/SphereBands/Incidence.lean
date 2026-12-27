module

public import BeyondBox.SphereBands.LogRows
public import BeyondBox.SphereBands.Normals
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Moving normal frames and the incidence ideal
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.SphereBands

variable {R K : Type*} [CommRing R] [Field K]
  {n d t k e : ℕ} {L : LocalFrame R K n}

/-- A change of the normal frame combined with common rescaling. -/
def rotate (D : Matrix (Fin k) (Fin k) R) (c : R)
    (y : Fin t → Fin k → R) (i : Fin t) (j : Fin k) : R :=
  ∑ l, c * D j l * y i l

theorem rotate_sub (D : Matrix (Fin k) (Fin k) R) (c : R)
    (y : Fin t → Fin k → R) (i q : Fin t) (j : Fin k) :
    rotate D c y i j - rotate D c y q j = ∑ l, c * D j l * (y i l - y q l) := by
  simp [rotate, mul_sub, sum_sub_distrib]

/-- For the lower bound only one direction of the frame equivalence is
needed. The transformed differences still vanish to the required order. -/
theorem rotated_order (D : Matrix (Fin k) (Fin k) R) (c : R)
    (y : Fin t → Fin k → R) (i q : Fin t) (j : Fin k)
    (h : ∀ l, L.s^e ∣ y i l - y q l) :
    L.s^e ∣ rotate D c y i j - rotate D c y q j := by
  rw [rotate_sub]
  exact dvd_sum fun l _ => dvd_mul_of_dvd_right (h l) _

theorem projected_row (D : Matrix (Fin k) (Fin k) R) (c : R)
    (y : Fin t → Fin k → R) (i q : Fin t) (j : Fin k)
    (h : ∀ l, L.s^e ∣ y i l - y q l)
    (add : ∀ a x z, L.D a (x-z) = L.D a x - L.D a z) :
    L.Difference e ((fun a => L.ι (L.D a (rotate D c y i j))) -
      (fun a => L.ι (L.D a (rotate D c y q j)))) := by
  obtain ⟨g, hg⟩ := rotated_order D c y i q j h
  refine ⟨g, fun a => ?_⟩
  rw [← hg, add, map_sub]
  rfl

/-- The incidence polynomial of a single projected site. -/
def incidence (w : Fin k → Fin d → R) (x : Fin t → Fin d → R) (i q : Fin t)
    (j : Fin k) : R :=
  ∑ l, w j l * (x i l - x q l)

theorem incidence_eq (w : Fin k → Fin d → R) (x : Fin t → Fin d → R) (i q : Fin t)
    (j : Fin k) :
    incidence w x i q j = (∑ l, w j l * x i l) - ∑ l, w j l * x q l := by
  simp [incidence, mul_sub, sum_sub_distrib]

/-- Independence of all real normals in the chart domain follows from
nonsingularity of the Gram matrix. -/
theorem frame_independent {ν : ℝ} {v : Normals k d} (h : v ∈ chartDomain k d ν)
    (a : Fin k → ℝ) (ha : ∀ l, (∑ j, a j * v j l) = 0) : ∀ j, a j = 0 := by
  have hdet : (gram v).det ≠ 0 :=
    ne_of_gt (lt_of_le_of_lt (show 0 ≤ (ν/2)^2 * ∏ j, ∑ i, v j i ^ 2 from
      mul_nonneg (sq_nonneg _) (prod_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)) h)
  have hl : LinearIndependent ℝ (gram v) := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  apply Fintype.linearIndependent_iff.mp hl a
  funext i
  calc
    _ = ∑ l, (∑ j, a j * v j l) * v i l := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gram, Matrix.of_apply,
        mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
    _ = 0 := by simp [ha]

end BeyondBox.SphereBands
