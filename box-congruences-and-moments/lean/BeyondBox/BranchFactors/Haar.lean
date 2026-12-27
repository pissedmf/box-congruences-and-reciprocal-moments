module

public import BeyondBox.BranchFactors.Mass
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Nat.Totient

/-!
# Primitive Haar masses from finite quotient lines
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace BeyondBox.BranchFactors

variable {G H : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    [AddCommGroup H] [Fintype H]

/-- Mass of the preimage of a finite set under a continuous quotient onto
a finite group. Only measurability of its fibres is needed. -/
theorem quotient_mass (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsAddLeftInvariant μ] (π : G →+ H) (hs : Function.Surjective π)
    (hm : ∀ y : H, MeasurableSet (π ⁻¹' {y})) (S : Finset H) :
    μ.real (π ⁻¹' (S : Set H)) = (S.card : ℝ) / Fintype.card H := by
  have hu : ∀ y : H, μ.real (π ⁻¹' {y}) = μ.real (π ⁻¹' {0}) := by
    intro y
    obtain ⟨z,rfl⟩ := hs y
    have hz : (fun t => z+t) ⁻¹' (π ⁻¹' {π z}) = π ⁻¹' {0} := by
      ext
      simp
    rw [← hz,measureReal_def,measureReal_def,measure_preimage_add]
  have hx : ∀ T : Finset H, μ.real (π ⁻¹' (T : Set H)) =
      (T.card:ℝ) * μ.real (π ⁻¹' {0}) := by
    intro T
    rw [← sum_measureReal_preimage_singleton T (fun y _ => hm y)]
    simp only [hu,sum_const,nsmul_eq_mul]
  have h₁ : (Fintype.card H:ℝ) * μ.real (π ⁻¹' {0}) = 1 := by
    simpa using (hx univ).symm
  rw [hx S,eq_div_iff (by positivity : (Fintype.card H:ℝ) ≠ 0),mul_assoc,
    mul_comm (μ.real _),h₁,mul_one]

/-- A projective residue line has exactly φ(q) representatives primitive
modulo q. A unit coordinate supplies a left inverse for the scaling. -/
def unitLine {q : ℕ} [NeZero q] (a : ZMod q) (vertical : Bool) :
    Finset (ZMod q × ZMod q) :=
  univ.image (fun u : (ZMod q)ˣ =>
    if vertical then (a*(u:ZMod q),(u:ZMod q)) else ((u:ZMod q),a*(u:ZMod q)))

theorem unitLine_card {q : ℕ} [NeZero q] (a : ZMod q) (vertical : Bool) :
    (unitLine a vertical).card = Nat.totient q := by
  rw [unitLine,card_image_of_injective,card_univ,ZMod.card_units_eq_totient]
  intro x y h
  apply Units.ext
  cases vertical
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma totient_mass {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((Nat.totient (p ^ (k+1))) : ℝ) / (p ^ (k+1) : ℝ)^2 =
      atLeast (p:ℝ) (k+1) := by
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [Nat.totient_prime_pow_succ hp,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.pos,Nat.cast_one,
    atLeast,Real.rpow_neg hp'.le,Real.rpow_natCast,pow_succ]
  field_simp
  ring

variable {p : ℕ} [Fact p.Prime]

theorem line_mass (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ]
    (k : ℕ) (π : G →+ (ZMod (p^(k+1)) × ZMod (p^(k+1)))) (hs : Function.Surjective π)
    (hm : ∀ y, MeasurableSet (π ⁻¹' {y}))
    (a : ZMod (p^(k+1))) (vertical : Bool) :
    μ.real (π ⁻¹' (unitLine a vertical : Set _)) = atLeast (p:ℝ) (k+1) := by
  rw [quotient_mass μ π hs hm,unitLine_card,Fintype.card_prod,ZMod.card,Nat.cast_mul,
    Nat.cast_pow,← sq]
  exact totient_mass (show p.Prime from Fact.out) k

theorem primitive_mass (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsAddLeftInvariant μ] (π : G →+ (ZMod p × ZMod p)) (hs : Function.Surjective π)
    (hm : ∀ y, MeasurableSet (π ⁻¹' {y})) :
    μ.real (π ⁻¹' {(0:ZMod p × ZMod p)})ᶜ = 1 - (p:ℝ)^(-2:ℝ) := by
  have hp : p.Prime := Fact.out
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  rw [probReal_compl_eq_one_sub (hm _)]
  have h := quotient_mass μ π hs hm {(0:ZMod p × ZMod p)}
  rw [Finset.coe_singleton,card_singleton,Fintype.card_prod,ZMod.card,Nat.cast_mul,
    Nat.cast_one,one_div,← sq] at h
  rw [h,Real.rpow_neg hp'.le,Real.rpow_two]

end BeyondBox.BranchFactors
