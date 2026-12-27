module

public import BeyondBox.SphereBands.LogRows

/-!
# Order of the Jacobian at tangencies
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.SphereBands

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] {n e f m : ℕ}

namespace LocalFrame

/-- The coefficient of the pulled-back top form is evaluated before clearing
the logarithmic pole. The unit includes any harmless change of local frame. -/
structure Chart (L : LocalFrame R K n) (m e f : ℕ) where
  A : Matrix (Fin n) (Fin n) K
  rows : Finset (Fin n)
  count : rows.card = m
  diff : ∀ i ∈ rows, L.Difference e (A i)
  aux : ∀ i ∉ rows, L.Auxiliary (A i)
  u : Rˣ
  jac : A.det = L.ι (L.s ^ f * ↑u)

variable {L : LocalFrame R K n}

theorem Chart.factor (C : Chart L m e f) :
    ∃ b : R, L.s ^ (f+1) * ↑C.u = L.s ^ (m*e) * b := by
  let r := fun i => if i ∈ C.rows then L.s ^ e else 1
  have h (i j : Fin n) : ∃ z : R, L.ι (L.scale j) * C.A i j = L.ι (r i * z) := by
    by_cases hi : i ∈ C.rows
    · simpa [r, hi] using L.difference_entry (C.diff i hi) j
    simpa [r, hi] using L.auxiliary_entry (C.aux i hi) j
  choose b hb using h
  let B := Matrix.of b
  have H : L.ι.mapMatrix (Matrix.of (fun i j => r i * B i j)) =
      Matrix.of (fun i j => L.ι (L.scale j) * C.A i j) := by
    ext i j
    exact (hb i j).symm
  have hd := congrArg Matrix.det H
  rw [← RingHom.map_det, det_mul_column, det_mul_row, C.jac, ← map_prod, ← map_mul] at hd
  have hr : (∏ i, r i) = L.s ^ (m*e) := by
    unfold r
    rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const, C.count, ← pow_mul, mul_comm e]
  have hs : (∏ i, L.scale i) = L.s := by simp [scale]
  rw [hr, hs] at hd
  refine ⟨B.det, ?_⟩
  rw [pow_succ', mul_assoc]
  exact L.inj hd.symm

theorem Chart.order (C : Chart L m e f) : m * e ≤ f + 1 := by
  obtain ⟨b, hb⟩ := C.factor
  apply (pow_dvd_pow_iff L.nonzero L.nonunit).mp
  refine ⟨b * ↑(C.u⁻¹), ?_⟩
  rw [← mul_assoc, ← hb, mul_assoc, Units.mul_inv, mul_one]

end LocalFrame

/-- This is local differential data. No lower bound on the discrepancy is a
field of the witness. -/
def DifferentialWitness (m e f : ℕ) : Prop :=
  ∃ (R K : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Field K) (n : ℕ)
    (L : LocalFrame R K n), Nonempty (LocalFrame.Chart L m e f)

theorem jacobian_order (h : DifferentialWitness m e f) : m * e ≤ f + 1 := by
  obtain ⟨R, K, _, _, _, n, L, ⟨C⟩⟩ := h
  exact C.order

/-- A prime of multiplicity e contributes at least (m-1)e. -/
theorem local_discrepancy (h : e ≠ 0 → DifferentialWitness m e f) : (m-1)*e ≤ f := by
  by_cases he : e = 0
  · simp [he]
  have ho := jacobian_order (h he)
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_mul] at ho
    simp only [Nat.succ_sub_one]
    omega

end BeyondBox.SphereBands
