module

public import BeyondBox.SphereBands.Families
public import BeyondBox.SphereBands.Grid
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# A full grid of integer normal approximations
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands

variable {d k M D t : ℕ} {R δ η B : ℝ} {m : Measurement d M}
  {v : Normals k M} {w : Parameters k M} {T : Set (Normals k M)}

def origin (v : Normals k M) (R : ℝ) : Parameters k M :=
  fun p => ⌊R^2 * v p.1 p.2⌋

theorem grid_error (hw : OnGrid (origin v R) D w) (j : Fin k) (i : Fin M) :
    |(w (j,i) : ℝ) - R^2 * v j i| ≤ D + (1 : ℝ) := by
  obtain ⟨n, hn, he⟩ := hw (j,i)
  rw [he]
  simp only [origin, Int.cast_add, Int.cast_natCast]
  have hn' : (n : ℝ) ≤ D := by exact_mod_cast hn
  apply abs_le.mpr
  constructor
  · linarith [Int.lt_floor_add_one (R^2 * v j i), Nat.cast_nonneg (α := ℝ) n,
      Nat.cast_nonneg (α := ℝ) D]
  linarith [Int.floor_le (R^2 * v j i)]

theorem grid_admissible (hw : OnGrid (origin v R) D w)
    (hη : 0 < η) (hB : 1 ≤ B) (hv : ∀ j i, |v j i| ≤ B)
    (ht : ∀ c : Normals k M, (∀ j i, |c j i - v j i| ≤ η) →
      c ∈ T ∧ ∀ j, ∃ i, η ≤ |c j i|)
    (hR : 1 ≤ R) (hb : (D+1 : ℝ) / η ≤ R) :
    Admissible T w (η * R^2) ((B+(D+1 : ℝ)) * R^2) := by
  have hR' : 0 < R := by linarith
  have h1 : 1 ≤ R^2 := one_le_pow₀ hR
  have h2 : R ≤ R^2 := by nlinarith
  have hs : 0 < R^2 := by positivity
  have hg (j i) : |scaled w (R^2) j i - v j i| ≤ η := by
    rw [scaled, div_sub' hs.ne', abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact (grid_error hw j i).trans (((div_le_iff₀ hη).mp (hb.trans h2)).trans_eq (mul_comm _ _))
  obtain ⟨hT, hl⟩ := ht _ hg
  refine ⟨⟨_, hs, hT⟩, ?_, ?_, by positivity, one_le_mul_of_one_le_of_one_le
    (by linarith [Nat.cast_nonneg (α := ℝ) D]) h1⟩
  · intro j
    obtain ⟨i, hi⟩ := hl j
    rw [scaled, abs_div, abs_of_pos hs, le_div_iff₀ hs] at hi
    exact ⟨i, hi⟩
  intro j i
  have h := abs_le.mp (grid_error hw j i)
  have h' := abs_le.mp (hv j i)
  have hu := mul_le_mul_of_nonneg_left h'.2 hs.le
  have hd := mul_le_mul_of_nonneg_left h'.1 hs.le
  have hs' := le_mul_of_one_le_right (show 0 ≤ (D+1 : ℝ) by positivity) h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem grid_measurement (hm : BoundedMeasurement m) (hw : OnGrid (origin v R) D w)
    (hR : 1 ≤ R) {x : Fin d → ℤ} (hx : OnSphere R x) (j : Fin k) :
    |Measured m R (fun i => (w (j,i) : ℝ)) x - R^2 * Measured m R (v j) x| ≤
      (M : ℝ) * ((D+1 : ℝ) * R) := by
  unfold Measured
  rw [mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Fin M, (D+1 : ℝ) * R := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_assoc, ← sub_mul, abs_mul]
      exact mul_le_mul (grid_error hw j i) (hm R hR x hx i) (abs_nonneg _) (by positivity)
    _ = _ := by simp

def errorConstant (M D : ℕ) (η : ℝ) := 2 * ((M : ℝ) * (D+1 : ℝ) + 1) / η

/-- The cost R^(-1-δ) holds for every grid point and every pair of sites. -/
theorem grid_agreement (hm : BoundedMeasurement m) (hw : OnGrid (origin v R) D w)
    (hR : 1 ≤ R) (hδ : δ < 1) (hη : 0 < η)
    {A : Finset (Fin d → ℤ)} {a : Fin k → ℝ} (hA : Narrow m R δ v a A)
    {X : Fin t → Fin d → ℤ} (hX : ∀ i, X i ∈ A) :
    Agreement m R X w (η * R^2) (errorConstant M D η * R^(-δ) / R) := by
  have hr : 0 < R := by linarith
  have hr' : R ≤ R^2 * R^(-δ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hR (show (1 : ℝ) ≤ 2 + -δ by linarith)
    simpa [Real.rpow_add hr] using h
  intro p q j
  let u := fun i => (w (j,i) : ℝ)
  have bound (l : Fin t) :
      |Measured m R u (X l) - R^2 * a j| ≤
        ((M : ℝ) * (D+1 : ℝ) + 1) * (R^2 * R^(-δ)) := by
    obtain ⟨hx, hy⟩ := hA _ (hX l)
    apply (abs_sub_le _ (R^2 * Measured m R (v j) (X l)) _).trans
    have h := grid_measurement hm hw hR hx j
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg R)]
    have h' := mul_le_mul_of_nonneg_left (hy j) (sq_nonneg R)
    have h'' := mul_le_mul_of_nonneg_left hr' (show 0 ≤ (M : ℝ) * (D+1 : ℝ) by positivity)
    unfold u
    linarith
  refine (abs_sub_le _ (R^2 * a j) _).trans ?_
  rw [abs_sub_comm (R^2 * a j)]
  apply (add_le_add (bound p) (bound q)).trans_eq
  unfold errorConstant
  field_simp
  ring

end BeyondBox.SphereBands
