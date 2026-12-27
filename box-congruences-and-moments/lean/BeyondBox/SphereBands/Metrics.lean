module

public import BeyondBox.SphereBands.Jacobian
public import BeyondBox.SphereBands.Cone
public import BeyondBox.SphereBands.Families
public import Mathlib.Tactic.Linarith

/-!
# Local divisor metrics and the lower discrepancy height
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands

variable {d k t M : ℕ}

/-- A proper birational tower contributes a smooth Jacobian order plus its
orders of intersection with pulled-back vertex zero sections. -/
structure Tower (d : ℕ) where
  length : ℕ
  block : Fin length → ℕ
  mult : Fin length → ℕ
  smooth : ℕ

def Tower.order (V : Tower d) : ℤ :=
  V.smooth + ∑ i, vertexDiscrepancy d (V.block i) * V.mult i

theorem Tower.effective (V : Tower d) (hd : d = k+2) : 0 ≤ V.order :=
  cone_nonnegative hd V.block V.mult V.smooth

/-- Local heights of the two divisors in one of finitely many charts,
with the finite-place contribution written in effective orders. The
bounded remainder also absorbs exceptional primes and metric changes. -/
structure LocalMetrics (d m : ℕ) (gap hF C : ℝ) where
  n : ℕ
  e : Fin n → ℕ
  f : Fin n → ℕ
  β : Fin n → ℝ
  positive : ∀ i, 0 ≤ β i
  jac : ∀ i, e i ≠ 0 → DifferentialWitness m (e i) (f i)
  places : ℕ
  tower : Fin places → Tower d
  weight : Fin places → ℝ
  good : ∀ i, 0 ≤ weight i
  incidence : |(-Real.log gap) - ∑ i, (e i : ℝ) * β i| ≤ C
  discrepancy :
    |hF - ((∑ i, (f i : ℝ) * β i) +
      ∑ p, ((tower p).order : ℝ) * weight p)| ≤ C

/-- Effectivity at finite places and the stronger real discrepancy give
the global lower height estimate. -/
theorem LocalMetrics.lower {m : ℕ} {gap hF C : ℝ} (D : LocalMetrics d m gap hF C)
    (hd : d = k+2) :
    ((m-1 : ℕ) : ℝ) * (-Real.log gap) ≤ hF + (((m-1 : ℕ) : ℝ) + 1) * C := by
  have hr : ((m-1 : ℕ) : ℝ) * (∑ i, (D.e i : ℝ) * D.β i) ≤
      ∑ i, (D.f i : ℝ) * D.β i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast local_discrepancy (D.jac i))
      (D.positive i)
  have hg : 0 ≤ ∑ p, ((D.tower p).order : ℝ) * D.weight p :=
    sum_nonneg fun p _ => mul_nonneg
      (by exact_mod_cast (D.tower p).effective hd) (D.good p)
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp D.incidence).2
    (Nat.cast_nonneg (α := ℝ) (m-1))
  linarith only [hi, hr, hg, (abs_le.mp D.discrepancy).1]

/-- A pair of sites and a normal realizing the largest normalized gap.
This is a coordinate witness for the incidence norm in the local metric. -/
structure Gap (m : Measurement d M) (R : ℝ) (X : Fin t → Fin d → ℤ)
    (w : Parameters k M) (gap : ℝ) where
  p : Fin t
  q : Fin t
  j : Fin k
  norm : ℝ
  nonneg : 0 ≤ norm
  norm_sq : (∑ i, (w (j,i) : ℝ)^2) = norm^2
  positive : 0 < gap
  attains : gap * norm * R =
    |Measured m R (fun i => (w (j,i) : ℝ)) (X p) -
      Measured m R (fun i => (w (j,i) : ℝ)) (X q)|

theorem Gap.upper {m : Measurement d M} {R L U Δ gap : ℝ} {X : Fin t → Fin d → ℤ}
    {w : Parameters k M} {T : Set (Normals k M)}
    (G : Gap m R X w gap) (hR : 0 < R) (hw : Admissible T w L U)
    (h : Agreement m R X w L Δ) : gap ≤ Δ := by
  obtain ⟨i, hi⟩ := hw.lower G.j
  have h' := (single_le_sum (f := fun l => (w (G.j,l) : ℝ)^2)
    (fun l _ => sq_nonneg _) (mem_univ i)).trans_eq G.norm_sq
  have hn : L ≤ G.norm :=
    hi.trans (le_of_sq_le_sq (by rwa [sq_abs]) G.nonneg)
  apply le_of_mul_le_mul_right _ hw.positive
  apply le_of_mul_le_mul_right _ hR
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn G.positive.le) hR.le).trans
  rw [G.attains]
  exact h G.p G.q G.j

end BeyondBox.SphereBands
