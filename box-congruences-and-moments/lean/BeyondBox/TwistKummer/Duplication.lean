module

public import BeyondBox.TwistKummer.Heights
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Tactic.FinCases

/-!
# Uniform height defect for the short Weierstrass duplication quartics
-/

@[expose] public section

noncomputable section

open Height WeierstrassCurve Real
open scoped Classical

namespace BeyondBox.TwistKummer.Duplication

def short (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

variable {A B : ℤ}

theorem elliptic (h : 4*A^3 + 27*B^2 ≠ 0) : (short A B).IsElliptic := by
  have hd : (short A B).Δ = -16 * (4*(A:ℚ)^3 + 27*(B:ℚ)^2) := by
    simp only [Δ, short, b₂, b₄, b₆, b₈]
    ring
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [hd]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast h)

/-- The quartics on x are independent of the twist. -/
def double (A B : ℤ) (z : Fin 2 → ℚ) : Fin 2 → ℚ :=
  ![z 0^4 - 2*(A:ℚ)*z 0^2*z 1^2 - 8*(B:ℚ)*z 0*z 1^3 + (A:ℚ)^2*z 1^4,
    4*z 1*(z 0^3 + A*z 0*z 1^2 + B*z 1^3)]

def diagonal (z : Fin 2 → ℚ) : Fin 3 → ℚ :=
  ![z 0 * z 0, z 0 * z 1 + z 1 * z 0, z 1 * z 1]

/-- Specialize the symmetric addition-subtraction map to two copies
of the same x. The third coordinate vanishes identically. -/
theorem add_sub (A B : ℤ) (z : Fin 2 → ℚ) :
    (fun i ↦ (addSubMap (short A B) i).eval (diagonal z)) =
      ![double A B z 0, double A B z 1, 0] := by
  funext i
  fin_cases i <;> simp [addSubMap, short, b₂, b₄, b₆, b₈, diagonal, double] <;> ring

private theorem vec (x : Fin 2 → ℚ) : ![x 0, x 1] = x := by
  funext i
  fin_cases i <;> rfl

theorem log_naive (x : ℚ) : logHeight ![x, 1] = log (naive x) := by
  rw [← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max, naive]
  congr 1
  simp [Nat.cast_max]

/-- The symmetric-square height estimates in Mathlib give a common
one-step bound over ℚ, without passing to varying quadratic fields. -/
theorem bounded (h : 4*A^3 + 27*B^2 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin 2 → ℚ,
      |logHeight (double A B z) - 4 * logHeight z| ≤ C := by
  let : (short A B).IsElliptic := elliptic h
  obtain ⟨U, hu⟩ := Height.abs_logHeight_sym2_sub_le ℚ
  obtain ⟨V, hv⟩ :=
    WeierstrassCurve.Affine.abs_logHeight_addSubMap_sub_two_mul_logHeight_le (short A B)
  refine ⟨max 0 (2*U+V), le_max_left _ _, ?_⟩
  intro z
  by_cases hz : z = 0
  · subst z
    have hd : double A B 0 = 0 := by
      funext i
      fin_cases i <;> simp [double]
    rw [hd, logHeight_zero]
    simp
  have hzz : ![z 0, z 1] ≠ 0 := by rwa [vec z]
  have hdiag : |logHeight (diagonal z) - (logHeight z + logHeight z)| ≤ U := by
    simpa only [diagonal, vec z] using hu hzz hzz
  have hadd := hv (diagonal z)
  rw [add_sub, logHeight_cons_cons_cons_zero, vec] at hadd
  apply le_trans _ (le_max_right 0 (2 * U + V))
  exact abs_le.mpr ⟨by linarith only [abs_le.mp hdiag, abs_le.mp hadd],
    by linarith only [abs_le.mp hdiag, abs_le.mp hadd]⟩

end BeyondBox.TwistKummer.Duplication
