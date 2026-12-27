module

public import BeyondBox.SphereCaps.Form
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp

/-!
# Six coordinate patches of a positive quadric
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereCaps

variable {Q : Form} {x y : Vec ℝ} {s : ℝ} {j : Fin 3}

/-- The supporting half space at a point of an ellipsoid. -/
theorem Form.support (Q : Form) (he : Q.q x = Q.q y) :
    ∑ i, Q.grad x i * (y i - x i) ≤ 0 := by
  have hh := Q.q_add x (y-x)
  rw [add_sub_cancel,he] at hh
  simp only [Pi.sub_apply] at hh
  linarith [Q.q_nonneg (y-x)]

def Facet (Q : Form) (x : Vec ℝ) (j : Fin 3) : Prop :=
  ∀ i, |Q.grad x i| ≤ |Q.grad x j|

theorem facet_pos (hx : x ≠ 0) (hj : Facet Q x j) : 0 < |Q.grad x j| := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (Q.grad_nonzero hx)
  exact (abs_pos.mpr hi).trans_le (hj i)

theorem support_bound (he : Q.q x = Q.q y) (hj : Facet Q x j)
    (h : ∀ i : Fin 2, |y (j.succAbove i) - x (j.succAbove i)| ≤ s/2) :
    Q.grad x j * (y j - x j) ≤ |Q.grad x j| * s := by
  have hh := Q.support he
  rw [Fin.sum_univ_succAbove _ j,Fin.sum_univ_two] at hh
  have hi (i : Fin 2) :
      -(Q.grad x (j.succAbove i) * (y (j.succAbove i) - x (j.succAbove i))) ≤
        |Q.grad x j| * (s/2) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul (hj _) (h i) (abs_nonneg _) (abs_nonneg _)
  linarith only [hh,hi 0,hi 1]

theorem recover_coordinate (he : Q.q x = Q.q y) (hx : x ≠ 0) (hy : y ≠ 0)
    (hj : Facet Q x j) (hk : Facet Q y j) (hs : 0 ≤ Q.grad x j ↔ 0 ≤ Q.grad y j)
    (h : ∀ i : Fin 2, |y (j.succAbove i) - x (j.succAbove i)| ≤ s/2) :
    |y j - x j| ≤ s := by
  have hh := support_bound he hj h
  have hh' := support_bound he.symm hk (fun i => by rw [abs_sub_comm]; exact h i)
  have ha := facet_pos hx hj
  have hb := facet_pos hy hk
  by_cases hv : 0 ≤ Q.grad x j
  · rw [abs_of_nonneg hv] at hh ha
    rw [abs_of_nonneg (hs.mp hv)] at hh' hb
    exact abs_le.mpr ⟨by linarith [le_of_mul_le_mul_left hh' hb],le_of_mul_le_mul_left hh ha⟩
  have hx' := lt_of_not_ge hv
  have hy' := lt_of_not_ge (mt hs.mpr hv)
  rw [abs_of_neg hx'] at hh ha
  rw [abs_of_neg hy'] at hh' hb
  have h₁ : x j - y j ≤ s := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hh]
  have h₂ : y j - x j ≤ s := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [hh']
  exact abs_le.mpr ⟨by linarith only [h₁],h₂⟩

theorem face_diameter (he : Q.q x = Q.q y) (hx : x ≠ 0) (hy : y ≠ 0)
    (hj : Facet Q x j) (hk : Facet Q y j) (hs : 0 ≤ Q.grad x j ↔ 0 ≤ Q.grad y j)
    (hs' : 0 ≤ s) (h : ∀ i : Fin 2, |y (j.succAbove i) - x (j.succAbove i)| ≤ s/2) :
    ∀ k, |y k - x k| ≤ s := by
  intro k
  by_cases hkj : k = j
  · subst k
    exact recover_coordinate he hx hy hj hk hs h
  obtain ⟨i,rfl⟩ := (Fin.exists_succAbove_eq_iff.mpr hkj)
  exact (h i).trans (by linarith)

end BeyondBox.SphereCaps
