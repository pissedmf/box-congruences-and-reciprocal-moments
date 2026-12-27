module

public import BeyondBox.MarkedComparison.Geometric
public import BeyondBox.MarkedComparison.Retained

/-!
# A coordinate-width condition for relative errors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

/-- Dividing integer interval endpoints by the common residual preserves
a relative width bound, even in a singleton cell. -/
theorem narrow_div {a b u : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hu : 0 < u)
    (hab : (b : ℝ) ≤ (1 + ε) * (a + 1 : ℝ)) :
    (↑(b/u) : ℝ) ≤ (1 + ε) * ((↑(a/u) : ℝ) + 1) := by
  have hb : (↑(b/u) : ℝ) * u ≤ b := by exact_mod_cast Nat.div_mul_le_self b u
  have ha : (a : ℝ) + 1 ≤ ((↑(a/u) : ℝ) + 1) * u := by
    have ht : a / u < a / u + 1 := Nat.lt_succ_self _
    exact_mod_cast (Nat.div_lt_iff_lt_mul hu).mp ht
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hu : (0:ℝ) < u)
  rw [mul_assoc]
  exact hb.trans (hab.trans (mul_le_mul_of_nonneg_left ha (by positivity)))

/-- The manuscript's additive width M times epsilon gives the relative
bound whenever every eligible positive integer is at least M. -/
theorem narrow_width {a b : ℕ} {ε M : ℝ} (hε : 0 ≤ ε) (hM : M ≤ (a : ℝ) + 1)
    (hw : (b : ℝ) - ((a:ℝ)+1) ≤ M * ε) :
    (b : ℝ) ≤ (1 + ε) * ((a:ℝ) + 1) := by
  nlinarith [mul_le_mul_of_nonneg_right hM hε]

namespace Partition

variable {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {S : Search κ} {t : Tag} {J : κ → Finset ℕ}

theorem fromBox_narrow (A : S.Labels t (Option ι)) (hJ : ∀ i x, x ∈ J i → 0 < x)
    (I : Intervals J (S.coord t.1) γ) {ε : ℝ} (hε : 0 ≤ ε)
    (hn : ∀ y, ∀ c ∈ I.cells y, (I.upper y c : ℝ) ≤ (1 + ε) * ((I.lower y c : ℝ) + 1))
    (y : κ → ℕ) (hy : y ∈ A.rows (Fintype.piFinset J))
    (c : γ) (hc : c ∈ (fromBox A hJ I).cells y) :
    ((fromBox A hJ I).hi y c : ℝ) ≤ (1 + ε) * (((fromBox A hJ I).lo y c : ℝ)+1) := by
  have hp := A.row_pos (positive_box hJ) hy
  have hu : 0 < y (S.coord t.1) := Nat.pos_of_dvd_of_pos (dvd_prod_of_mem y (mem_univ _)) hp
  exact narrow_div hε hu (hn _ _ hc)

end Partition

end BeyondBox.MarkedComparison
