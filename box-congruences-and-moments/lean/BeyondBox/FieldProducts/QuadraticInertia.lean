module

public import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.Tactic.LinearCombination

/-!
# Ramification at divisors of a quadratic discriminant
-/

@[expose] public section

noncomputable section

open NumberField
open scoped Classical

namespace BeyondBox.FieldProducts


/-- Two maps from an integral quadratic algebra agree modulo any prime
containing the discriminant. This also holds in residue characteristic two. -/
theorem agree_mod_discr {R : Type*} [CommRing R] [IsDomain R] {P : Ideal R}
    (hp : P.IsPrime) {a b : ℤ} (hd : ((QuadraticAlgebra.discr a b : ℤ) : R) ∈ P)
    (f g : QuadraticAlgebra ℤ a b →+* R) (x : QuadraticAlgebra ℤ a b) :
    f x - g x ∈ P := by
  let w : QuadraticAlgebra ℤ a b := QuadraticAlgebra.omega
  have rt (r : QuadraticAlgebra ℤ a b →+* R) :
      r w * r w = a + b * r w := by
    rw [← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_add, map_mul]
    simp [w]
  have hh : (f w - g w) * (f w + g w - b) = 0 := by
    linear_combination rt f - rt g
  have hw : f w - g w ∈ P := by
    rcases mul_eq_zero.mp hh with h | h
    · rw [h]
      exact P.zero_mem
    · have he : (f w - g w) ^ 2 = ((QuadraticAlgebra.discr a b : ℤ) : R) := by
        rw [← QuadraticAlgebra.discr_intCast, QuadraticAlgebra.discr_def]
        linear_combination (f w - 3 * g w + b) * h + 4 * rt g
      exact hp.mem_of_pow_mem 2 (he.symm ▸ hd)
  rw [← QuadraticAlgebra.re_smul_add_im_smul x]
  simp only [zsmul_eq_mul, map_add, map_mul, map_one, map_intCast]
  convert P.mul_mem_left (x.im : R) hw using 1
  dsimp [w]
  ring

/-- The inertia subgroup is the entire group in a quadratic field if
the discriminant belongs to the prime. -/
theorem quadratic_inertia (E : Type*) [Field E] [CharZero E]
    [Algebra.IsQuadraticExtension ℚ E] (P : Ideal (𝓞 E)) (hP : P.IsPrime)
    (hd : ((discr E : ℤ) : 𝓞 E) ∈ P) : P.inertia Gal(E/ℚ) = ⊤ := by
  obtain ⟨e⟩ := QuadraticField.nonempty_algEquiv_quadraticAlgebra_int E
  have h : ((QuadraticAlgebra.discr (discr E / 4) (discr E % 4) : ℤ) : 𝓞 E) ∈ P := by
    rw [← QuadraticField.discr_eq_quadraticAlgebra_discr e.toRingEquiv]
    exact hd
  refine eq_top_iff.mpr fun σ _ x ↦ ?_
  obtain ⟨z, rfl⟩ := e.symm.surjective x
  exact agree_mod_discr hP h
    ((MulSemiringAction.toRingHom Gal(E/ℚ) (𝓞 E) σ).comp e.symm.toRingHom)
    e.symm.toRingHom z

end BeyondBox.FieldProducts
