module

public import BeyondBox.SquareAlgebra.Field
public import BeyondBox.SquareAlgebra.Polynomial
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Data.Int.Lemmas

/-!
# The exact index of the monogenic quintic order
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra.Example

open Module NumberField Polynomial

variable {A : Type*} [CommRing A]

theorem power_span {z : A} (h : g z = 0) :
    Submodule.span ℤ (Set.range fun i : Fin 5 => z ^ i.val) =
    (Algebra.adjoin ℤ {z}).toSubmodule := by
  have he : aeval z G = 0 := by simpa [G, g, map_ofNat] using h
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ z) _
  intro u hu
  change u ∈ Algebra.adjoin ℤ {z} at hu
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hu
  obtain ⟨f,rfl⟩ := (aeval z).mem_range.mp hu
  refine PowerBasis.mem_span_pow'.mpr ⟨f %ₘ G, ?_, ?_⟩
  · have hl := degree_modByMonic_lt f G_monic
    rw [degree_eq_natDegree G_monic.ne_zero, G_degree] at hl
    exact hl
  · conv_lhs => rw [← modByMonic_add_div f G]
    rw [map_add, map_mul, he, zero_mul, add_zero]

theorem index_power_order [Module.Free ℤ A] [Module.Finite ℤ A] (b : Basis (Fin 5) ℤ A)
    {z : A} (h : g z = 0) (hm : Moments z) (hb : Algebra.discr ℤ b = (n : ℤ)^2) :
    Nat.card (A ⧸ (Algebra.adjoin ℤ {z}).toSubmodule) = 847 := by
  let w := fun i : Fin 5 => z ^ i.val
  have hd : Algebra.discr ℤ w = (847 * (n : ℤ))^2 := power_discr hm
  have hli : LinearIndependent ℤ w := by
    by_contra hn
    rw [Algebra.discr_zero_of_not_linearIndependent ℤ hn] at hd
    exact (by decide : (0 : ℤ) ≠ (847 * (n : ℤ))^2) hd
  have hdet := Algebra.discr_of_matrix_vecMul (⇑b) (b.toMatrix w)
  rw [Basis.toMatrix_map_vecMul, hd, hb, mul_pow] at hdet
  rw [← power_span h, ← Submodule.natAbs_det_basis_change b _ (Basis.span hli)]
  have he : (fun i => ((Basis.span hli i : _) : A)) = w :=
    funext (Basis.coe_span_apply hli)
  change (b.det (fun i => ((Basis.span hli i : _) : A))).natAbs = _
  rw [he, Basis.det_apply]
  change _ = (847 : ℤ).natAbs
  exact Int.natAbs_eq_iff_sq_eq.mpr
    (mul_right_cancel₀ (by decide : (n : ℤ)^2 ≠ 0) hdet.symm)

def integralRoot : 𝓞 K := ⟨y, y_integral root_eq⟩

theorem power_index : Nat.card ((𝓞 K) ⧸ (Algebra.adjoin ℤ {integralRoot}).toSubmodule) = 847 := by
  obtain ⟨b,_⟩ := explicit_basis
  refine index_power_order b ?_ (integer_moments power power_eq root_eq) ?_
  · have he : algebraMap (𝓞 K) K integralRoot = y := rfl
    apply RingOfIntegers.ext
    simpa only [g, he, RingOfIntegers.coe_eq_algebraMap, map_add, map_sub, map_mul,
      map_pow, map_ofNat, map_zero] using root_eq
  · rw [NumberField.discr_eq_discr K b, field_discriminant]
    decide

theorem eleven :
    11^2 ∣ Nat.card ((𝓞 K) ⧸ (Algebra.adjoin ℤ {integralRoot}).toSubmodule) ∧
    ¬ (11:ℤ) ∣ NumberField.discr K := by
  rw [power_index, field_discriminant]
  decide

end BeyondBox.SquareAlgebra.Example
