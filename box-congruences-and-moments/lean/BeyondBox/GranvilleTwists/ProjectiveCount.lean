module

public import BeyondBox.GranvilleTwists.Lattice

/-!
# The projection-degree exponent in the rational normalization estimate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {A : Type*} {U : Set A}

/-- The exponent before replacing it by the uniform linear estimate.
The two coordinates are the primitive parameters of the normalization. -/
theorem Parametrization.projective_count (D : Parametrization U)
    {P C : ℝ} (hP : 1 ≤ P) (hC : 1 ≤ C) (S : Finset A)
    (hs : ∀ z ∈ S, z ∈ U ∧ D.height z ^ D.degree ≤ C*P) :
    (S.card:ℝ) ≤ 9 * C^(2/(D.degree:ℝ)) * P^(2/(D.degree:ℝ)) := by
  have he := D.high
  have hd : D.degree ≠ 0 := by omega
  have hd' : (D.degree:ℝ) ≠ 0 := by exact_mod_cast hd
  have hcp := one_le_mul_of_one_le_of_one_le hC hP
  have hcp' := zero_le_one.trans hcp
  let B := (C*P) ^ (1/(D.degree:ℝ))
  have hB : 1 ≤ B := Real.one_le_rpow hcp (by positivity)
  have hpow : B^D.degree = C*P := by
    rw [show B = (C*P) ^ (1/(D.degree:ℝ)) from rfl,← Real.rpow_mul_natCast hcp',
      div_mul_cancel₀ _ hd',Real.rpow_one]
  let e : A → Fin 1 × (Fin 2 → ℤ) := fun x ↦ (0,D.e x)
  have inj : Set.InjOn e U := fun _ hx _ hy h ↦ D.injective hx hy (congrArg Prod.snd h)
  refine (integer_box e inj S hB ?_).trans (le_of_eq ?_)
  · intro x hx
    obtain ⟨hu,hx'⟩ := hs x hx
    refine ⟨hu,fun i ↦ (D.coord x hu i).trans ?_⟩
    by_contra! h
    have hh := pow_lt_pow_left₀ h (zero_le_one.trans hB) hd
    rw [hpow] at hh
    exact hh.not_ge hx'
  · rw [Nat.cast_one,one_mul,mul_pow]
    unfold B
    rw [← Real.rpow_mul_natCast hcp',show 1/(D.degree:ℝ)*((2:ℕ):ℝ)=2/(D.degree:ℝ)
      by push_cast; ring,Real.mul_rpow (zero_le_one.trans hC) (zero_le_one.trans hP)]
    ring

end BeyondBox.GranvilleTwists
