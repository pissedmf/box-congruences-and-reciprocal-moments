module

public import BeyondBox.SphereBands.Coordinates

/-!
# Primitive product coordinates and heights of inverse maps
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereBands


open BoxMoments.Metrics

def Primitive {ι : Type*} [Fintype ι] (x : ι → ℤ) : Prop :=
  univ.gcd (fun i => (x i).natAbs) = 1

theorem projective_nonneg {ι : Type*} [Fintype ι] (x : ι → ℤ) :
    0 ≤ projective x := Real.log_nonneg (le_max_left ..)

theorem component_le {ι : Type*} [Fintype ι] {x : ι → ℤ} (hx : Primitive x) (i : ι) :
    BoxMoments.Geometry.hInt (x i) ≤ projective x := by
  unfold projective
  rw [show univ.gcd (fun j => (x j).natAbs) = 1 from hx, Nat.div_one]
  exact Real.log_le_log (level_pos _) (max_le_max le_rfl (Nat.cast_le.mpr
    (le_sup (f := fun j => (x j).natAbs) (mem_univ i))))

variable {d k M t : ℕ} {X : Fin t → Fin d → ℤ} {w : Parameters k M}

structure PrimitiveProduct (X : Fin t → Fin d → ℤ) (w : Parameters k M) : Prop where
  sites : Primitive (Function.uncurry X)
  normal : ∀ j : Fin k, Primitive (fun i : Fin M => w (j,i))

theorem normalHeight_nonneg (w : Parameters k M) : 0 ≤ normalHeight w :=
  sum_nonneg fun _ _ => projective_nonneg _

theorem tupleHeight_nonneg (X : Fin t → Fin d → ℤ) : 0 ≤ tupleHeight X :=
  projective_nonneg _

theorem total_primitive (h : PrimitiveProduct X w) :
    total (inputs X w) ≤ Fintype.card (Variables d k M t) * (tupleHeight X + normalHeight w) := by
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  rcases i with p | p
  · exact (component_le h.sites p).trans (le_add_of_nonneg_right (normalHeight_nonneg _))
  refine (component_le (h.normal p.1) p.2).trans ?_
  apply le_add_of_nonneg_of_le (tupleHeight_nonneg _)
  exact single_le_sum (f := fun j => projective (fun i : Fin M => w (j,i)))
    (fun _ _ => projective_nonneg _) (mem_univ p.1)

theorem Inverse.bound_primitive (I : Inverse d k M t) :
    ∃ B : ℝ, 0 < B ∧ ∀ X w, PrimitiveProduct X w →
      I.height X w ≤ B * (tupleHeight X + normalHeight w) + B := by
  obtain ⟨A, ha, hb⟩ := BoxMoments.Metrics.bound I.image
  let n := Fintype.card (Variables d k M t)
  have ha' : 0 < A := by linarith
  refine ⟨A * (n+1 : ℝ), by positivity, ?_⟩
  intro X w h
  have hlog := add_nonneg (tupleHeight_nonneg X) (normalHeight_nonneg w)
  apply (hb (inputs X w)).trans
  unfold n
  linarith only [mul_le_mul_of_nonneg_left (total_primitive h) ha'.le,
    mul_nonneg ha'.le hlog,
    mul_nonneg ha'.le (Nat.cast_nonneg (α := ℝ) (Fintype.card (Variables d k M t)))]

end BeyondBox.SphereBands
