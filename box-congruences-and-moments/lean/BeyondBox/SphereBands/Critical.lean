module

public import BeyondBox.SphereBands.Jacobian
public import Mathlib.Tactic.Abel

/-!
# Changing regular volume rows to logarithmic projection rows
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.SphereBands

variable {K : Type*} [Field K] {n : ℕ}

namespace LocalFrame

variable {R : Type*} [CommRing R] {L : LocalFrame R K n}

/-- Differentiating the rotated sphere equation in every local coordinate
gives the relation used by the critical-row determinant computation. -/
theorem uv_relation {k : ℕ} (L : LocalFrame R K n) (y : Fin k → R) (u v : R)
    (h : (∑ l, y l ^ 2) + u*v = 1)
    (add : ∀ i x z, L.D i (x+z) = L.D i x + L.D i z) :
    (∑ l, (2*L.ι (y l)) • (fun j => L.ι (L.D j (y l)))) +
      L.ι v • (fun j => L.ι (L.D j u)) + L.ι u • (fun j => L.ι (L.D j v)) = 0 := by
  funext i
  let d := AddMonoidHom.mk' (L.D i) (add i)
  have h1 : d 1 = 0 := by
    have he := L.mul i 1 1
    rw [one_mul, one_mul, mul_one] at he
    exact add_left_cancel (show L.D i 1 + d 1 = L.D i 1 + 0 by rw [add_zero]; exact he.symm)
  have hd : d ((∑ l, y l ^ 2) + u*v) = 0 := by rw [h, h1]
  have he (x : R) : d (x^2) = 2*x*L.D i x := by
    change L.D i (x^2) = _
    rw [pow_two, L.mul]
    ring
  rw [map_add, map_sum, show d (u*v) = _ from L.mul i u v] at hd
  simp_rw [he] at hd
  have hh := congrArg L.ι hd
  simp only [map_zero, map_add, map_sum, map_mul, map_ofNat] at hh
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [add_assoc, add_comm (L.ι v * _), mul_comm (L.ι v)]
  exact hh

end LocalFrame

/-- The differentiated sphere equation supplies precisely the row relation
in the critical determinant identity. The omitted y-coordinate is a unit.
No injectivity of the indexing map for the other rows is needed. -/
theorem critical_relation {k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    {i j : Fin n} (hij : i ≠ j) (u v : K) (y : Fin k → K)
    (dy : Fin k → Fin n → K) (a : Fin k) (idx : Fin k → Fin n)
    (hi : ∀ l, l ≠ a → idx l ≠ i)
    (he : ∀ l, l ≠ a → dy l = A (idx l))
    (h : (∑ l, (2*y l) • dy l) + v • A j + u • A i = 0) :
    ∃ b : Fin n → K, (2*y a) • dy a =
      (-u) • A i + ∑ l ∈ univ.erase i, b l • A l := by
  let b := fun r => (if r = j then v else 0) +
    ∑ l ∈ univ.erase a, if r = idx l then 2*y l else 0
  have hb : (∑ r ∈ univ.erase i, b r • A r) =
      v • A j + ∑ l ∈ univ.erase a, (2*y l) • dy l := by
    funext p
    simp only [b, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, sum_mul, ite_mul, zero_mul]
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
      sum_comm]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    have hla := (mem_erase.mp hl).1
    rw [sum_ite_eq', ite_eq_left (mem_erase.mpr ⟨hi l hla, mem_univ _⟩), he l hla]
  refine ⟨fun r => -b r, ?_⟩
  simp only [neg_smul, sum_neg_distrib, hb]
  rw [← add_sum_erase _ _ (mem_univ a)] at h
  rw [← neg_add]
  apply eq_neg_of_add_eq_zero_left
  abel_nf at h ⊢
  exact h

/-- In a critical chart, row i initially holds dv and row j holds du.
At the generic point the other terms in
(2 y_l) dy_l = -u dv - v du - ∑_{a ≠ l} (2 y_a) dy_a
are combinations of the remaining rows. The 1/u cancels exactly. -/
theorem critical_volume (A : Matrix (Fin n) (Fin n) K)
    {i j : Fin n} (hij : i ≠ j) (c u : K) (hu : u ≠ 0) (dy : Fin n → K)
    (b : Fin n → K)
    (h : c • dy = (-u) • A i + ∑ l ∈ univ.erase i, b l • A l) :
    c * (((A.updateRow i dy).updateRow j (u⁻¹ • A j)).det) = -A.det := by
  have ht : c * (A.updateRow i dy).det = -u * A.det := by
    rw [← det_updateRow_smul, h, det_updateRow_sum_aux _ _ (notMem_erase _ _), smul_eq_mul]
  rw [det_updateRow_smul, show ((A.updateRow i dy).updateRow j (A j)) =
      A.updateRow i dy from by
        have he : (A.updateRow i dy) j = A j := Matrix.updateRow_ne hij.symm
        simpa only [he] using Matrix.updateRow_eq_self (A.updateRow i dy) j]
  rw [mul_left_comm, ht, neg_mul, mul_neg, inv_mul_cancel_left₀ hu]

def differences (A : Matrix (Fin n) (Fin n) K) (I : Finset (Fin n))
    (base : Fin n → Fin n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i ∈ I then A i j - A (base i) j else A i j

/-- Inserting the df_ij in place of dy_ij is a determinant-preserving
sequence of row operations. Base rows are left fixed. -/
theorem differences_det (A : Matrix (Fin n) (Fin n) K)
    (I : Finset (Fin n)) (base : Fin n → Fin n) (h : ∀ i ∈ I, base i ∉ I) :
    (differences A I base).det = A.det := by
  induction I using Finset.induction_on with
  | empty => simp [differences]; rfl
  | @insert i I hi ih =>
    have hb := h i (mem_insert_self ..)
    have hi' := (not_or.mp (mt mem_insert.mpr hb))
    have hs (l : Fin n) (hl : l ∈ I) : base l ∉ I :=
      fun he => h l (mem_insert_of_mem hl) (mem_insert_of_mem he)
    let B := differences A I base
    have he : differences A (insert i I) base =
        B.updateRow i (B i + (-1:K) • B (base i)) := by
      ext l j
      by_cases hl : l = i
      · subst l
        simp [B, differences, hi, hi'.2, sub_eq_add_neg]
      rw [Matrix.updateRow_ne hl]
      simp [B, differences, hl]
    rw [he, det_updateRow_add_smul_self _ (Ne.symm hi'.1)]
    exact ih hs

namespace LocalFrame

variable {R : Type*} [CommRing R] {L : LocalFrame R K n} {m e f : ℕ}

/-- The pre-adaptation matrix records the differentials in regular
coordinates. At a critical site the unit c denotes 2 y_l. -/
inductive Adapted (L : LocalFrame R K n) (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K → Prop
  | regular : Adapted L A A
  | critical {B : Matrix (Fin n) (Fin n) K} (hB : Adapted L A B)
      {i j : Fin n} (hij : i ≠ j) (c : Rˣ) (u : K) (hu : u ≠ 0)
      (dy b : Fin n → K)
      (relation : L.ι c • dy = (-u) • B i + ∑ l ∈ univ.erase i, b l • B l) :
      Adapted L A ((B.updateRow i dy).updateRow j (u⁻¹ • B j))

theorem Adapted.unit {A B : Matrix (Fin n) (Fin n) K}
    (h : Adapted L A B) : ∃ a : Rˣ, B.det = L.ι a * A.det := by
  induction h with
  | regular => refine ⟨1, ?_⟩; simp
  | @critical B i₀ i j hij c u hu dy b relation ih =>
    obtain ⟨a, ha⟩ := ih
    have hc := critical_volume B hij _ u hu dy b relation
    refine ⟨-(c⁻¹ * a), ?_⟩
    have hcn : L.ι c ≠ 0 := (c.isUnit.map L.ι).ne_zero
    apply mul_left_cancel₀ hcn
    rw [hc, ha, Units.val_neg, Units.val_mul, map_neg, map_mul]
    rw [neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

/-- Raw spherical charts, before replacing projected-coordinate rows
by rows of differences. -/
structure Spherical (L : LocalFrame R K n) (m e f : ℕ) where
  A : Matrix (Fin n) (Fin n) K
  B : Matrix (Fin n) (Fin n) K
  initial : Adapted L A B
  u : Rˣ
  jac : A.det = L.ι (L.s ^ f * ↑u)
  rows : Finset (Fin n)
  count : rows.card = m
  base : Fin n → Fin n
  disjoint : ∀ i ∈ rows, base i ∉ rows
  diff : ∀ i ∈ rows, L.Difference e (B i - B (base i))
  aux : ∀ i ∉ rows, L.Auxiliary (B i)

theorem Spherical.chart (C : Spherical L m e f) : Nonempty (Chart L m e f) := by
  obtain ⟨b, hb⟩ := C.initial.unit
  refine ⟨⟨differences C.B C.rows C.base, C.rows, C.count, ?_, ?_, b*C.u, ?_⟩⟩
  · intro i hi
    have he : differences C.B C.rows C.base i = C.B i - C.B (C.base i) := by
      funext j
      simp [differences, hi]
    rw [he]
    exact C.diff i hi
  · intro i hi
    have he : differences C.B C.rows C.base i = C.B i := by
      funext j
      simp [differences, hi]
    rw [he]
    exact C.aux i hi
  rw [differences_det _ _ _ C.disjoint, hb, C.jac, ← map_mul, Units.val_mul]
  congr 1
  ring

/-- Raw spherical volume rows certify the input used in LocalMetrics. -/
theorem Spherical.witness {R K : Type} [CommRing R] [IsDomain R] [Field K]
    {L : LocalFrame R K n} (C : Spherical L m e f) : DifferentialWitness m e f :=
  ⟨R, K, inferInstance, inferInstance, inferInstance, n, L, C.chart⟩

end LocalFrame

end BeyondBox.SphereBands
