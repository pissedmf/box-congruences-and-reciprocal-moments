module

public import BeyondBox.CubicHessian.Gradient
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Three simple roots in the central fibre
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicHessian

open Polynomial Icosahedron SquareAlgebra

variable {K : Type*} [Field K]

theorem central_units (hchar : (64980000 : K) ≠ 0) :
    (2 : K) ≠ 0 ∧ (3 : K) ≠ 0 ∧ 1 * J (1 : K) 0 ≠ 0 := by
  have h : (64980000 : K) = 2*3*(1*J 1 0)*7600 := by unfold J; ring
  rw [h] at hchar
  obtain ⟨h₁, _⟩ := mul_ne_zero_iff.mp hchar
  obtain ⟨h₂,h₃⟩ := mul_ne_zero_iff.mp h₁
  exact ⟨(mul_ne_zero_iff.mp h₂).1,(mul_ne_zero_iff.mp h₂).2,h₃⟩

theorem central_simple (hchar : (64980000 : K) ≠ 0) {x : K} (hx : R 1 0 x = 0) :
    Rv 1 0 x ≠ 0 :=
  R_simple 1 0 x (central_units hchar).1 (central_units hchar).2.2 hx

theorem central_roots [IsAlgClosed K] (hchar : (64980000 : K) ≠ 0) :
    ∃ x : Fin 3 → K, Function.Injective x ∧ ∀ i, R 1 0 (x i) = 0 := by
  let p : K[X] := RPoly 1 0
  have hd : p.natDegree = 3 := RPoly_degree _ _ (central_units hchar).2.1
  have hs : p.Separable := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K p p.derivative).mpr
    intro x
    change p.eval x ≠ 0 ∨ p.derivative.eval x ≠ 0
    by_cases hx : R 1 0 x = 0
    · right
      have he : p.derivative.eval x = Rv 1 0 x := by
        rw [show p = RPoly 1 0 from rfl, RPoly_cubic]
        simp [Rv, derivative_mul]
        ring
      rw [he]
      exact central_simple hchar hx
    · exact Or.inl (by simpa [p] using hx)
  have hc : p.roots.toFinset.card = 3 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs),
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hd]
  let e := (p.roots.toFinset.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => ?_⟩
  have hi := Multiset.mem_toFinset.mp (e i).property
  have hp : p ≠ 0 := by intro h; rw [h,natDegree_zero] at hd; contradiction
  simpa [IsRoot,p] using (mem_roots hp).mp hi

end BeyondBox.CubicHessian
