module

public import BeyondBox.GranvilleCount.Finite
public import BeyondBox.GranvilleTwists.Kernel
public import Mathlib.Data.Int.ModEq

/-!
# The two discriminant classes and their common modulus
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleCount

open BeyondBox.GranvilleTwists

/-- The unrestricted count and the two disjoint counts needed for ordering
quadratic fields by discriminant. -/
inductive Part
  | all
  | one
  | other

def Part.accept : Part → ℤ → Prop
  | .all, _ => True
  | .one, D => D ≡ 1 [ZMOD 4]
  | .other, D => ¬ D ≡ 1 [ZMOD 4]

def Part.test : Part → ℤ → ℕ → Prop
  | .all, _, _ => True
  | .one, u, d => u ≡ (d:ℤ)^2 [ZMOD 4 * (d:ℤ)^2]
  | .other, u, d => ¬ u ≡ (d:ℤ)^2 [ZMOD 4 * (d:ℤ)^2]

theorem mod_four_test {u D : ℤ} {d : ℕ} (h : u = D * (d:ℤ)^2) (hd : 0 < d) :
    u ≡ (d:ℤ)^2 [ZMOD 4 * (d:ℤ)^2] ↔ D ≡ 1 [ZMOD 4] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, h,
    show (d : ℤ)^2 - D * (d:ℤ)^2 = (1-D) * (d:ℤ)^2 by ring]
  exact mul_dvd_mul_iff_right (show (d:ℤ)^2 ≠ 0 by positivity)

theorem Part.correct (a : Part) {u : ℤ} (hu : u ≠ 0) :
    a.test u (squarePart u) ↔ a.accept (kernel u) := by
  cases a with
  | all => rfl
  | one => exact mod_four_test (decomp u) (part_pos hu)
  | other => exact not_congr (mod_four_test (decomp u) (part_pos hu))

/-- The unrestricted and restricted tests can all be tabulated modulo `4u²`,
where `u = d*k`. -/
theorem Part.periodic (a : Part) {x y : ℤ} {d k : ℕ}
    (h : x ≡ y [ZMOD 4 * ((d*k:ℕ):ℤ)^2]) :
    (a.test x d ∧ ((d*k:ℕ):ℤ)^2 ∣ x) ↔
      (a.test y d ∧ ((d*k:ℕ):ℤ)^2 ∣ y) := by
  have ht := h.of_dvd (show (4 * (d:ℤ)^2) ∣ 4 * ((d*k:ℕ):ℤ)^2 from
    mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (by
      rw [Nat.cast_mul]
      exact dvd_mul_right _ _) _))
  have hs := h.of_dvd (dvd_mul_left (((d*k:ℕ):ℤ)^2) 4)
  have he : x ≡ (d:ℤ)^2 [ZMOD 4 * (d:ℤ)^2] ↔ y ≡ (d:ℤ)^2 [ZMOD 4 * (d:ℤ)^2] :=
    ⟨ht.symm.trans, ht.trans⟩
  have hd : ((d*k:ℕ):ℤ)^2 ∣ x ↔ ((d*k:ℕ):ℤ)^2 ∣ y := by
    rw [← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
    exact ⟨hs.symm.trans, hs.trans⟩
  cases a <;> simp only [test, he, hd]

variable {A : Type*}

def trial (a : Part) (F : A → ℤ) (n : ℕ) (T : ℝ) (x : A) (m : ℕ) : Prop :=
  ((F x).natAbs:ℝ) ≤ T^(n:ℝ) * (m:ℝ)^2 ∧ a.test (F x) m

theorem trial_correct (a : Part) (F : A → ℤ) (n : ℕ) (T : ℝ) {x : A} (hx : F x ≠ 0) :
    trial a F n T x (squarePart (F x)) ↔
      ((kernel (F x)).natAbs:ℝ) ≤ T^(n:ℝ) ∧ a.accept (kernel (F x)) := by
  have hq : 0 < (squarePart (F x) : ℝ) := by exact_mod_cast part_pos hx
  rw [trial, natAbs_decomp, Nat.cast_mul, Nat.cast_pow,
    mul_le_mul_iff_left₀ (pow_pos hq _), a.correct hx]

def congruenceCount (a : Part) (F : A → ℤ) (n : ℕ) (B : ℝ → Finset A)
    (e : ℝ) (T : ℝ) (m k : ℕ) : ℝ :=
  e * ((B T).filter fun x ↦ trial a F n T x m ∧ ((m*k:ℕ):ℤ)^2 ∣ F x).card

theorem congruenceCount_eq (a : Part) (F : A → ℤ) (n : ℕ) (B : ℝ → Finset A)
    (hF : ∀ x, F x ≠ 0) (e T : ℝ) :
    congruenceCount a F n B e T =
      fun m k ↦ e * cell (B T) (fun x ↦ squarePart (F x)) (trial a F n T) m k := by
  funext m k
  simp only [congruenceCount, cell, sq_dvd_iff (hF _)]

end BeyondBox.GranvilleCount
