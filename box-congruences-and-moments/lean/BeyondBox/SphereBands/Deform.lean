module

public import BeyondBox.SphereBands.Families
public import BeyondBox.SphereBands.Grid
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Ring

/-!
# Deforming every isotropic tuple to a nonzero common level
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereBands

variable {d k M t : ℕ}

def level (u : ℂ) : Set (Fin d → ℂ) := {x | ∑ i, x i ^ 2 = u}

abbrev Variables (d k M t : ℕ) := (Fin t × Fin d) ⊕ (Fin k × Fin M)

private theorem pair_direction {x : Fin d → ℂ} {p q : Fin d} (hp : p ≠ q)
    (hne : x q ^ 2 + x p ^ 2 ≠ 0) :
    ∃ v : Fin d → ℂ, (∑ i, x i * v i) = 0 ∧ (∑ i, v i ^ 2) = 1 := by
  let y := fun i => (if i = p then x q else 0) + (if i = q then -x p else 0)
  have hp' : (∑ i, x i * y i) = 0 := by
    simp [y, mul_add, mul_ite, sum_add_distrib, mul_comm (x p) (x q)]
  have hq : (∑ i, y i ^ 2) = x q ^ 2 + x p ^ 2 := by
    calc
      _ = ∑ i, ((if i = p then x q ^ 2 else 0) + (if i = q then x p ^ 2 else 0)) := by
        apply sum_congr rfl
        intro i _
        by_cases e : i = p
        · subst i
          simp [y, hp]
        by_cases e' : i = q
        · subst i
          simp [y, hp.symm]
        simp [y, e, e']
      _ = _ := by simp [sum_add_distrib]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x q ^ 2 + x p ^ 2)⁻¹ (show 0 < 2 by decide)
  refine ⟨fun i => z * y i, ?_, ?_⟩
  · simp_rw [mul_left_comm (x _) z]
    rw [← mul_sum, hp', mul_zero]
  simp only [mul_pow, ← mul_sum, hz, hq, inv_mul_cancel₀ hne]

/-- A simultaneous deformation away from the zero level needs one
orthogonal unit direction in each block, including a zero block. -/
theorem orthogonal_unit (hd : 3 ≤ d) (x : Fin d → ℂ) (hx : x ∈ level 0) :
    ∃ v : Fin d → ℂ, (∑ i, x i * v i) = 0 ∧ (∑ i, v i ^ 2) = 1 := by
  by_cases hz : x = 0
  · subst x
    let p : Fin d := ⟨0, by omega⟩
    refine ⟨fun i => if i = p then 1 else 0, by simp, ?_⟩
    simp [ite_pow]
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hz
  change x p ≠ 0 at hp
  have h : ∃ q, p ≠ q ∧ x q ^ 2 + x p ^ 2 ≠ 0 := by
    by_contra! h
    have hh : (∑ i : Fin d, (x i ^ 2 + x p ^ 2)) = x p ^ 2 + x p ^ 2 :=
      sum_eq_single_of_mem p (mem_univ _) (fun i _ hi => h i hi.symm)
    change (∑ i, x i ^ 2) = 0 at hx
    rw [sum_add_distrib, hx, zero_add, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← two_mul] at hh
    have he := mul_right_cancel₀ (pow_ne_zero 2 hp) hh
    have hd' : d = 2 := by exact_mod_cast he
    omega
  obtain ⟨q, hq, hn⟩ := h
  exact pair_direction hq hn

theorem deform_norm (x y : Fin d → ℂ) (hx : x ∈ level 0)
    (hxy : (∑ i, x i * y i) = 0) (hy : (∑ i, y i ^ 2) = 1) (z : ℂ) :
    (fun i => x i + z * y i) ∈ level (z^2) := by
  change ∑ i, (x i + z*y i)^2 = z^2
  change (∑ i, x i ^ 2) = 0 at hx
  calc
    _ = ∑ i, (x i^2 + 2*z*(x i*y i) + z^2*y i^2) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hx, hxy, hy]
      ring

private theorem move_parameter {P : MvPolynomial Unit ℂ} (hn : eval (fun _ => 0) P ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ eval (fun _ => c) P ≠ 0 := by
  let S := (range (P.totalDegree+1)).image fun n : ℕ => (n : ℂ)+1
  by_contra! h
  have hz : P = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset P (fun _ => S)
    · intro i
      have hi : Function.Injective (fun n : ℕ => (n : ℂ)+1) := by
        intro n m e
        change (n : ℂ)+1 = (m : ℂ)+1 at e
        exact_mod_cast add_right_cancel e
      unfold S
      rw [card_image_of_injective _ hi, card_range]
      exact Nat.lt_succ_of_le (degreeOf_le_totalDegree P i)
    intro z he
    obtain ⟨n, _, hn'⟩ := mem_image.mp (he ())
    have eq : z = fun _ => (n : ℂ)+1 := by
      funext u
      cases u
      exact hn'.symm
    rw [eq]
    exact h _ (by exact_mod_cast (Nat.succ_ne_zero n))
  exact hn (hz ▸ map_zero _)

/-- No density assumption on the nonzero stratum is necessary for the
exceptional form. Its value at a zero-level tuple can also be moved. -/
theorem nonzero_level (hd : 3 ≤ d) {P : MvPolynomial (Variables d k M t) ℚ}
    {x : Fin t → Fin d → ℂ} {w : Fin k × Fin M → ℂ} {u : ℂ}
    (hx : ∀ i, x i ∈ level u) (hn : aeval (join (Function.uncurry x) w) P ≠ 0) :
    ∃ (v : ℂ) (y : Fin t → Fin d → ℂ), v ≠ 0 ∧ (∀ i, y i ∈ level v) ∧
      aeval (join (Function.uncurry y) w) P ≠ 0 := by
  by_cases hu : u = 0
  swap
  · exact ⟨u, x, hu, hx, hn⟩
  subst u
  choose y hxy hy using fun i => orthogonal_unit hd _ (hx i)
  let g : Variables d k M t → MvPolynomial Unit ℂ := Sum.elim
    (fun p => C (x p.1 p.2) + X () * C (y p.1 p.2)) (fun p => C (w p))
  let Q := eval₂Hom C g (MvPolynomial.map (algebraMap ℚ ℂ) P)
  have he (z : ℂ) : eval (fun _ => z) Q =
      aeval (join (Function.uncurry (fun i l => x i l + z*y i l)) w) P := by
    unfold Q
    rw [eval_section, ← eval_complex]
    congr 2
    funext i
    cases i <;> simp [g, join, Function.uncurry]
  have h0 : eval (fun _ => 0) Q ≠ 0 := by
    rw [he]
    simpa using hn
  obtain ⟨z, hz, hq⟩ := move_parameter h0
  rw [he] at hq
  exact ⟨z^2, _, pow_ne_zero _ hz, fun i => deform_norm _ _ (hx i) (hxy i) (hy i) z, hq⟩

end BeyondBox.SphereBands
