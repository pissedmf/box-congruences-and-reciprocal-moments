module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Ring

/-!
# The polynomial path test and the no-short-kernel property
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

open Polynomial

/-- The first two digits move on a line through any solution while the two
measurements remain constant as polynomials. -/
theorem insensitive_path {K : Type*} [Field K] {a b c x y z d l : K}
    (hb : b ≠ 0) (h : (a*x + b*y + c) * (z+d) = l) :
    let P := C x + C b * X
    let Q := C y - C a * X
    P.eval 0 = x ∧ Q.eval 0 = y ∧ P.natDegree = 1 ∧
      C a * P + C b * Q + C c = C (a*x + b*y + c) ∧
      (C a * P + C b * Q + C c) * (C z + C d) = C l := by
  intro P Q
  have he : C a * P + C b * Q + C c = C (a*x + b*y + c) := by
    unfold P Q
    simp only [map_add, map_mul]
    ring
  refine ⟨by simp [P],by simp [Q],?_,he,?_⟩
  · rw [show P = C b * X + C x by unfold P; rw [add_comm], natDegree_add_C,
      natDegree_C_mul_X _ hb]
  · rw [he, ← map_add, ← map_mul, h]

variable {p X₀ Y₀ : ℕ} {a b c : ZMod p}

def digits (X₀ Y₀ : ℕ) : Finset (ℤ × ℤ) := Ico (0:ℤ) X₀ ×ˢ Ico (0:ℤ) Y₀

def readout (a b c : ZMod p) (z : ℤ × ℤ) := a * z.1 + b * z.2 + c

def Proper (a b c : ZMod p) (X₀ Y₀ : ℕ) : Prop :=
  Set.InjOn (readout a b c) ↑(digits X₀ Y₀)

theorem Proper.shorten (hp : Proper a b c X₀ Y₀) {x y : ℕ} (hx : x ≤ X₀) (hy : y ≤ Y₀) :
    Proper a b c x y := by
  apply Set.InjOn.mono _ hp
  intro z hz
  obtain ⟨hu,hv⟩ := mem_product.mp (show z ∈ digits x y from hz)
  exact mem_product.mpr ⟨Ico_subset_Ico le_rfl (Int.ofNat_le.mpr hx) hu,
    Ico_subset_Ico le_rfl (Int.ofNat_le.mpr hy) hv⟩

theorem Proper.kernel (hp : Proper a b c X₀ Y₀) {u v : ℤ}
    (hu : |u| < (X₀:ℤ)) (hv : |v| < (Y₀:ℤ)) (he : a*u + b*v = 0) :
    u = 0 ∧ v = 0 := by
  rw [abs_lt] at hu hv
  have h₁ : (max u 0, max v 0) ∈ digits X₀ Y₀ := by
    simp only [digits, mem_product, mem_Ico]
    omega
  have h₂ : (max (-u) 0, max (-v) 0) ∈ digits X₀ Y₀ := by
    simp only [digits, mem_product, mem_Ico]
    omega
  have heq : readout a b c (max u 0, max v 0) = readout a b c (max (-u) 0, max (-v) 0) := by
    have su : max u 0 = u + max (-u) 0 := by omega
    have sv : max v 0 = v + max (-v) 0 := by omega
    simp only [readout, su, sv, Int.cast_add, mul_add]
    rw [add_add_add_comm, he, zero_add]
  have h := hp h₁ h₂ heq
  simp only [Prod.mk.injEq] at h
  omega

/-- On a proper box the value z determines the remaining two integer digits.
This keeps distinct projected sites distinct in the curve reduction. -/
theorem Proper.z_separates [Fact p.Prime] (hp : Proper a b c X₀ Y₀)
    {u v : ℤ × ℤ} (hu : u ∈ digits X₀ Y₀) (hv : v ∈ digits X₀ Y₀)
    {z d l : ZMod p} (hl : l ≠ 0) (h₁ : readout a b c u * (z+d) = l)
    (h₂ : readout a b c v * (z+d) = l) : u = v := by
  have hz : z + d ≠ 0 := right_ne_zero_of_mul (h₁.trans_ne hl)
  exact hp hu hv (mul_right_cancel₀ hz (h₁.trans h₂.symm))

end BeyondBox.ProjectedBoxes
