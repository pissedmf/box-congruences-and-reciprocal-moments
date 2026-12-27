module

public import BeyondBox.SphereBands.Cover
public import BoxMoments.Metrics.Size

/-!
# Content removal and the ample-height distortion
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereBands

variable {d k M t : ℕ}

def tupleHeight (X : Fin t → Fin d → ℤ) : ℝ :=
  BoxMoments.Metrics.projective (Function.uncurry X)

def normalHeight (w : Parameters k M) : ℝ :=
  ∑ j : Fin k, BoxMoments.Metrics.projective (fun i : Fin M => w (j,i))

def inputs (X : Fin t → Fin d → ℤ) (w : Parameters k M) : Variables d k M t → ℤ :=
  Sum.elim (Function.uncurry X) w

/-- Clearing the common content of an integer projective representative
only lowers the maximum coordinate. -/
theorem projective_le {ι : Type*} [Fintype ι] (x : ι → ℤ) {R : ℝ} (hR : 1 ≤ R)
    (hx : ∀ i, |(x i : ℝ)| ≤ R) :
    BoxMoments.Metrics.projective x ≤ Real.log R := by
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left ..))
  apply max_le hR
  apply (Nat.cast_le.mpr (Nat.div_le_self ..)).trans
  rw [← Nat.le_floor_iff (by linarith : 0 ≤ R)]
  exact Finset.sup_le fun i _ => (Nat.le_floor_iff (by linarith : 0 ≤ R)).mpr
    (by simpa using hx i)

theorem tuple_bound {R : ℝ} (hR : 1 ≤ R) {X : Fin t → Fin d → ℤ}
    (hx : Common R X) : tupleHeight X ≤ Real.log R :=
  projective_le _ hR fun p => coord_bound (hx p.1) (zero_le_one.trans hR) p.2

theorem normal_bound {U : ℝ} (hU : 1 ≤ U) {w : Parameters k M}
    (hw : ∀ j i, |(w (j,i) : ℝ)| ≤ U) : normalHeight w ≤ k * Real.log U := by
  unfold normalHeight
  apply le_trans (b := ∑ _ : Fin k, Real.log U)
  · exact sum_le_sum fun j _ => projective_le _ hU (hw j)
  simp

theorem total_bound {R U : ℝ} (hR : 1 ≤ R) (hU : 1 ≤ U)
    {X : Fin t → Fin d → ℤ} {w : Parameters k M} (hx : Common R X)
    (hw : ∀ j i, |(w (j,i) : ℝ)| ≤ U) (hk : 1 ≤ k) :
    BoxMoments.Metrics.total (inputs X w) ≤
      Fintype.card (Variables d k M t) * (Real.log R + k * Real.log U) := by
  have h₁ := Real.log_nonneg hR
  have h₂ := Real.log_nonneg hU
  have he := le_mul_of_one_le_left h₂ (Nat.one_le_cast.mpr hk)
  unfold BoxMoments.Metrics.total
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro i _
  rcases i with p | p
  · apply le_trans (b := Real.log R)
    · exact Real.log_le_log (zero_lt_one.trans_le (le_max_left ..))
        (max_le hR (by
          simpa [inputs, Function.uncurry] using coord_bound (hx p.1) (zero_le_one.trans hR) p.2))
    linarith
  apply le_trans (b := Real.log U)
  · exact Real.log_le_log (zero_lt_one.trans_le (le_max_left ..))
      (max_le hU (by simpa [inputs] using hw p.1 p.2))
  linarith

/-- Projective coordinates of the birational inverse followed by a very
ample embedding. Coefficients have been cleared once and for all. -/
structure Inverse (d k M t : ℕ) where
  n : ℕ
  image : Fin (n+1) → MvPolynomial (Variables d k M t) ℤ

def Inverse.height (I : Inverse d k M t) (X : Fin t → Fin d → ℤ)
    (w : Parameters k M) : ℝ :=
  BoxMoments.Metrics.projective (fun j => eval (inputs X w) (I.image j))

theorem Inverse.bound (I : Inverse d k M t) (hk : 1 ≤ k) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R U : ℝ) (X : Fin t → Fin d → ℤ) (w : Parameters k M),
      1 ≤ R → 1 ≤ U → Common R X → (∀ j i, |(w (j,i) : ℝ)| ≤ U) →
      I.height X w ≤ B * (Real.log R + k * Real.log U) + B := by
  obtain ⟨A, ha, hb⟩ := BoxMoments.Metrics.bound I.image
  let n := Fintype.card (Variables d k M t)
  have ha' : 0 < A := by linarith
  refine ⟨A * (n+1 : ℝ), by positivity, ?_⟩
  intro R U X w hR hU hx hw
  have hu := total_bound hR hU hx hw hk
  have hlog := add_nonneg (Real.log_nonneg hR)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Real.log_nonneg hU))
  apply (hb (inputs X w)).trans
  unfold n
  linarith only [mul_le_mul_of_nonneg_left hu ha'.le, mul_nonneg ha'.le hlog,
    mul_nonneg ha'.le (Nat.cast_nonneg (α := ℝ) (Fintype.card (Variables d k M t)))]

end BeyondBox.SphereBands
