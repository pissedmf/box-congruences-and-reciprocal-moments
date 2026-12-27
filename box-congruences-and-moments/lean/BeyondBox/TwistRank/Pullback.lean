module

public import BeyondBox.TwistRank.Models
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Degree and branch divisibility from the cleared map equation
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.TwistRank

variable {f : Cubic} {F : ℚ[X]}

theorem SectionMap.jacobian_ne (m : SectionMap f F) :
    derivative m.A * m.B - m.A * derivative m.B ≠ 0 := by
  have aux (P : ℚ[X]) (h : P ∣ derivative P) : P.natDegree = 0 := by
    by_contra h'
    exact (natDegree_derivative_lt h').not_ge
      (natDegree_le_of_dvd h (derivative_ne_zero.mpr h'))
  intro h
  rw [sub_eq_zero] at h
  have hA : m.A ∣ derivative m.A :=
    m.coprime.dvd_of_dvd_mul_right (by rw [h]; exact dvd_mul_right _ _)
  have hB : m.B ∣ derivative m.B :=
    m.coprime.symm.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_left _ _)
  have hd := m.degree_eq
  rw [aux _ hA, aux _ hB] at hd
  have := m.nonlinear
  omega

/-- Cancelling a rational-function square leaves a squarefree divisor
on the numerator side. -/
theorem squarefree_pullback (P F J L : ℚ[X]) (hs : Squarefree F) (hL : L ≠ 0)
    (h : P * L^2 = F * J^2) : F ∣ P := by
  let g := GCDMonoid.gcd J L
  let u := J / g
  let v := L / g
  have hg : g ≠ 0 := gcd_ne_zero_of_right hL
  have h₁ : g*u=J := EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_left J L)
  have h₂ : g*v=L := EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_right J L)
  have huv : IsCoprime u v := isCoprime_div_gcd_div_gcd hL
  have he : P*v^2 = F*u^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    calc
      g^2*(P*v^2) = P*(g*v)^2 := by ring
      _ = F*(g*u)^2 := by rw [h₂,h₁,h]
      _ = _ := by ring
  have hv : IsUnit v := by
    apply hs
    rw [← pow_two]
    apply (huv.symm.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_left _ _
  exact (hv.pow 2).dvd_mul_right.mp (by rw [he]; exact dvd_mul_right _ _)

theorem SectionMap.pullback (m : SectionMap f F) (hs : Squarefree F) :
    F ∣ f.form m.A m.B * m.B ∧ f.form m.A m.B * m.B ≠ 0 ∧ m.L ≠ 0 := by
  have he : f.form m.A m.B * m.B * m.L^2 =
      F * (derivative m.A * m.B - m.A * derivative m.B)^2 := m.equation
  have h := mul_ne_zero hs.ne_zero (pow_ne_zero 2 m.jacobian_ne)
  rw [← he] at h
  have hL : m.L ≠ 0 := by rintro hz; simp [hz] at h
  exact ⟨squarefree_pullback _ _ _ _ hs hL he, left_ne_zero_of_mul h,hL⟩

theorem SectionMap.four_degree (m : SectionMap f F) (hs : Squarefree F) :
    F.natDegree ≤ 4*m.degree := by
  obtain ⟨hd,hp,-⟩ := m.pullback hs
  have ha : m.A.natDegree ≤ m.degree := (le_max_left _ _).trans m.degree_eq.le
  have hb : m.B.natDegree ≤ m.degree := (le_max_right _ _).trans m.degree_eq.le
  refine (natDegree_le_of_dvd hd hp).trans (natDegree_mul_le.trans ?_)
  have he : (f.form m.A m.B).natDegree ≤ 3*m.degree := by
    unfold Cubic.form
    refine natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_
    · rw [natDegree_pow]; omega
    · have h₂ : ((f.a : ℚ[X])*m.A^2).natDegree ≤ 2*m.degree :=
        natDegree_mul_le.trans (by rw [natDegree_intCast,natDegree_pow]; omega)
      exact natDegree_mul_le.trans (by omega)
    · have h₁ : ((f.b : ℚ[X])*m.A).natDegree ≤ m.degree :=
        natDegree_mul_le.trans (by rw [natDegree_intCast]; omega)
      exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
    · exact natDegree_mul_le.trans (by rw [natDegree_intCast,natDegree_pow]; omega)
  omega

theorem Model.four_degree {r : ℕ} {pos : Bool} (t : Model f r pos) (i : Fin r) :
    2*t.shape.genus+2 ≤ 4*(t.maps i).degree := by
  rw [← t.degree]
  exact (t.maps i).four_degree t.simple.squarefree

end BeyondBox.TwistRank
