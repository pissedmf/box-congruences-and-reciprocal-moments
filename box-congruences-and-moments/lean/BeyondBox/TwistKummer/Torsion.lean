module

public import BeyondBox.TwistKummer.Iterates
public import BeyondBox.TwistKummer.Canonical
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Torsion off the branch locus occurs on finitely many signed twists
-/

@[expose] public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine Height Filter Topology BeyondBox.TwistKummer.Duplication
open scoped Classical

namespace BeyondBox.TwistKummer.Geometric


variable {A B d : ℤ} {x y : ℚ} {P : (curve A B).Point} {z w : Fin 2 → ℚ}

/-- Any two rational representatives of the same geometric projective
point differ by a rational scalar. -/
theorem Rep.height_eq (hz : Rep P z) (hw : Rep P w) : logHeight z = logHeight w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw.ne_zero
  change w i ≠ 0 at hi
  obtain ⟨s, hs, h⟩ := hz
  obtain ⟨t, _, g⟩ := hw
  have hwi : (w i : K) ≠ 0 := by exact_mod_cast hi
  rw [g] at hwi
  have hzi : z i ≠ 0 := by
    suffices (z i : K) ≠ 0 by exact_mod_cast this
    rw [h]
    exact mul_ne_zero hs (right_ne_zero_of_mul hwi)
  have he : (z i / w i) • w = z := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi]
    suffices (z i : K) * (w j : K) = (z j : K) * (w i : K) by exact_mod_cast this
    rw [h, h, g, g]
    ring
  have hh := logHeight_smul_eq_logHeight w (div_ne_zero hzi hi)
  rwa [he] at hh

theorem torsion_bounded (h : 4*A^3 + 27*B^2 ≠ 0) (he : (d:ℚ)*y^2 = cubic A B x)
    (ht : IsOfFinAddOrder (point h d x y)) :
    ∃ C : ℝ, ∀ n : ℕ, sequence A B x n ≤ C := by
  let Q := point h d x y
  let idx : ℕ → Fin (addOrderOf Q) :=
    fun n ↦ ⟨2^n % addOrderOf Q, Nat.mod_lt _ ht.addOrderOf_pos⟩
  let val : Set.range idx → ℝ := fun i ↦ sequence A B x i.property.choose
  obtain ⟨C, hC⟩ := (Set.finite_range val).bddAbove
  refine ⟨C, ?_⟩
  intro n
  let r : Set.range idx := ⟨idx n, n, rfl⟩
  apply hC
  refine ⟨r, ?_⟩
  have hq : (2^r.property.choose : ℕ) • Q = (2^n : ℕ) • Q := by
    have hh := congrArg (fun i : Fin (addOrderOf Q) ↦ i.val • Q) r.property.choose_spec
    change (2^r.property.choose % addOrderOf Q) • Q = (2^n % addOrderOf Q) • Q at hh
    simpa only [mod_addOrderOf_nsmul] using hh
  have hl := iterate h he r.property.choose
  unfold Q at hq
  rw [hq] at hl
  exact hl.height_eq (iterate h he n)

theorem torsion_zero (h : 4*A^3 + 27*B^2 ≠ 0) (he : (d:ℚ)*y^2 = cubic A B x)
    (ht : IsOfFinAddOrder (point h d x y)) : canonical A B d x y = 0 := by
  obtain ⟨C, hc⟩ := torsion_bounded h he ht
  have hl : Tendsto (fun n : ℕ ↦ ((1:ℝ)/4)^n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/4)
        (by norm_num)).mul_const C
  have heq := tendsto_nhds_unique (canonical_limit h d x y)
    (squeeze_zero (fun n ↦ mul_nonneg (by positivity) (logHeight_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left (hc n) (by positivity)) hl)
  linarith only [heq]

theorem torsion_finite (h : 4*A^3 + 27*B^2 ≠ 0) :
    {d : ℤ | Squarefree d ∧ ∃ x y : ℚ, y ≠ 0 ∧ (d:ℚ)*y^2 = cubic A B x ∧
      IsOfFinAddOrder (point h d x y)}.Finite := by
  refine (exceptional h).subset ?_
  rintro d ⟨hd, x, y, hy, he, ht⟩
  exact ⟨hd, x, y, hy, he, torsion_zero h he ht⟩

end BeyondBox.TwistKummer.Geometric
