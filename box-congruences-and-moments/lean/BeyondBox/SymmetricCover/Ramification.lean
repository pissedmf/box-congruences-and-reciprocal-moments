module

public import BeyondBox.SymmetricCover.Sheets
public import BeyondBox.SymmetricCover.Branches
public import Mathlib.Algebra.Order.Group.Finset

/-!
# Exact fibre multiplicities of the cleared affine polynomial
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {K : Type*} [Field K] [CharZero K] {a : K}

def fibrePoly (a : K) :=
  (X ^ 2 + X + 1) ^ 3 - C a * X ^ 2 * (X + 1) ^ 2

def thirdBranch (K : Type*) [Field K] : K[X] := X ^ 2 + X + 1

def secondBranch (K : Type*) [Field K] : K[X] := (2 * X + 1) * (X - 1) * (X + 2)

omit [CharZero K] in
theorem fibrePoly_root (a x : K) : (fibrePoly a).IsRoot x ↔ fibre a x := by
  simp only [Polynomial.IsRoot.def, fibrePoly, eval_sub, eval_add, eval_pow, eval_mul, eval_X,
    eval_one, eval_C, sub_eq_zero]
  constructor
  · intro he
    refine ⟨?_, ?_, he⟩
    · intro e
      simp [e] at he
    · intro e
      have h : x = -1 := by linear_combination e
      simp [h] at he
  · exact fun h => h.2.2

omit [CharZero K] in
private theorem by_bezout {f u v : K[X]} {c : K} (hc : c ≠ 0)
    (e : u * f + v * derivative f = C c) : f.Separable := by
  rw [separable_def]
  refine ⟨C c⁻¹ * u, C c⁻¹ * v, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, e, ← map_mul, inv_mul_cancel₀ hc, map_one]

theorem third_separable : (thirdBranch K).Separable := by
  refine by_bezout (u := 4) (v := -2 * X - 1) (show (3 : K) ≠ 0 by norm_num) ?_
  unfold thirdBranch
  simp only [derivative_add, derivative_pow, derivative_X, derivative_one]
  norm_num
  simp only [map_ofNat]
  ring

theorem second_separable : (secondBranch K).Separable := by
  refine by_bezout (u := -12 * X - 6) (v := 4 * X ^ 2 + 4 * X - 5)
    (show (27 : K) ≠ 0 by norm_num) ?_
  unfold secondBranch
  simp only [derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_ofNat]
  norm_num
  simp only [map_ofNat]
  ring

set_option maxHeartbeats 900000 in
omit [CharZero K] in
/-- A Bezout identity with scalar a(4a - 27). -/
theorem ordinary_separable (ha : a ≠ 0) (hd : 4 * a - 27 ≠ 0) : (fibrePoly a).Separable := by
  let z := C a
  let u : K[X] := (-24 * z - 96) * X ^ 4 + (-48 * z - 192) * X ^ 3 +
    (16 * z ^ 2 - 14 * z - 252) * X ^ 2 + (16 * z ^ 2 + 10 * z - 156) * X +
    4 * z ^ 2 - 60 * z - 33
  let v : K[X] := (4 * z + 16) * X ^ 5 + (10 * z + 40) * X ^ 4 +
    (-4 * z ^ 2 + 4 * z + 70) * X ^ 3 + (-6 * z ^ 2 - 4 * z + 65) * X ^ 2 +
    (-2 * z ^ 2 + 20 * z + 41) * X + 11 * z + 11
  refine by_bezout (u := u) (v := v) (mul_ne_zero ha hd) ?_
  unfold u v z fibrePoly
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X,
    derivative_one, derivative_C, map_sub, map_mul]
  norm_num
  simp only [map_ofNat]
  ring

/-- A multiset with precisely n distinct roots, each of multiplicity e. -/
def rootShape (f : K[X]) (n e : ℕ) :=
  ∃ s : Multiset K, s.Nodup ∧ s.card = n ∧ f.roots = e • s

omit [CharZero K] in
theorem rootShape.exact {f : K[X]} {n e : ℕ} (h : rootShape f n e) (he : e ≠ 0) :
    f.roots.toFinset.card = n ∧ ∀ x ∈ f.roots, f.rootMultiplicity x = e := by
  obtain ⟨s, hs, hc, hr⟩ := h
  constructor
  · rw [hr, Multiset.toFinset_nsmul _ _ he, Multiset.toFinset_card_of_nodup hs, hc]
  · intro x hx
    have hm : x ∈ s := by
      have hk := Multiset.mem_toFinset.mpr hx
      rwa [hr, Multiset.toFinset_nsmul _ _ he, Multiset.mem_toFinset] at hk
    rw [← count_roots, hr, Multiset.count_nsmul, Multiset.count_eq_one_of_mem hs hm, mul_one]

variable [IsAlgClosed K]

theorem branch_shapes (a : K) :
    if a = 0 then rootShape (fibrePoly a) 2 3
    else if 4 * a - 27 = 0 then rootShape (fibrePoly a) 3 2
    else rootShape (fibrePoly a) 6 1 := by
  split
  next h =>
    subst a
    refine ⟨(thirdBranch K).roots, nodup_roots third_separable, ?_, ?_⟩
    · rw [IsAlgClosed.card_roots_eq_natDegree]
      unfold thirdBranch
      compute_degree!
    · simp only [fibrePoly, map_zero, zero_mul, sub_zero, roots_pow, thirdBranch]
  next ha =>
    split
    next h =>
      have hq : 4 * a = 27 := sub_eq_zero.mp h
      have e : C (4 : K) * fibrePoly a = secondBranch K ^ 2 := by
        unfold fibrePoly secondBranch
        rw [mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, hq]
        simp only [map_ofNat]
        ring
      refine ⟨(secondBranch K).roots, nodup_roots second_separable, ?_, ?_⟩
      · rw [IsAlgClosed.card_roots_eq_natDegree]
        unfold secondBranch
        compute_degree!
      · rw [← roots_C_mul (fibrePoly a) (show (4 : K) ≠ 0 by norm_num), e, roots_pow]
    next hd =>
      refine ⟨(fibrePoly a).roots, nodup_roots (ordinary_separable ha hd), ?_, by rw [one_smul]⟩
      rw [IsAlgClosed.card_roots_eq_natDegree]
      unfold fibrePoly
      compute_degree!

end BeyondBox.SymmetricCover
