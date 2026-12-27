module

public import BeyondBox.TwistKummer.Presentation
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.Polynomial.Degree.Units

/-!
# The squarefree model stays nonsplit over the algebraic closure
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.TwistKummer.BinaryForm


variable {g : ℕ} (F : BinaryForm g) {K : Type*} [Field K]

/-- The polynomial over the ground field. -/
def branch := F.poly.map (Int.castRingHom ℚ)

theorem branch_degree : F.branch.natDegree = 2*g+1 ∨ F.branch.natDegree = 2*g+2 := by
  unfold branch
  rw [natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from
    Int.cast_injective)]
  exact F.degree

theorem separable (i : ℚ →+* K) : (F.branch.map i).Separable :=
  (PerfectField.separable_iff_squarefree.mpr F.reduced).map

/-- A hypothetical square root in K(t), written in lowest terms,
would force both numerator and denominator to contain the branch factor. -/
theorem nonsquare (i : ℚ →+* K) {p q : K[X]} (hc : IsCoprime p q) :
    p^2 ≠ (F.branch.map i) * q^2 := by
  intro he
  let D := F.branch.map i
  have hs : Squarefree D := (F.separable i).squarefree
  have hp : D ∣ p :=
    (hs.dvd_pow_iff_dvd (n := 2) (by decide)).mp ⟨q^2, he⟩
  have hq : D ∣ q := by
    obtain ⟨r, hr⟩ := hp
    have he' : D * (D*r^2) = D * q^2 := by
      calc
        _ = p^2 := by rw [hr]; ring
        _ = _ := he
    apply (hs.dvd_pow_iff_dvd (n := 2) (by decide)).mp
    exact ⟨r^2, (mul_left_cancel₀ hs.ne_zero he').symm⟩
  obtain ⟨a,b,h⟩ := hc
  have hu : IsUnit D := isUnit_of_dvd_one (h ▸
    dvd_add (dvd_mul_of_dvd_right hp a) (dvd_mul_of_dvd_right hq b))
  have hd : (F.branch.map i).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_map_eq_of_injective i.injective] at hd
  rcases F.branch_degree with hg|hg <;> omega

end BeyondBox.TwistKummer.BinaryForm
