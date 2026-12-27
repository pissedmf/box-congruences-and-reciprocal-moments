module

public import BeyondBox.SpecializationFields.Power
public import BeyondBox.SpecializationFields.Orbit

/-!
# From marked parameters to unmarked fields and their moments
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.SpecializationFields

variable (Γ : Type*) [Group Γ] [Fintype Γ] {τ κ : Type*} [MulAction Γ τ]

def moment (S : Finset τ) (f : τ → κ) (j : ℕ) : ℝ :=
  ∑ k ∈ S.image f, ((fibre S f k).card : ℝ) ^ j

theorem moment_one (S : Finset τ) (f : τ → κ) : moment S f 1 = S.card := by
  simp only [moment, pow_one, ← Nat.cast_sum, fibre_sum]

/-- Full-set predictions with a common, explicitly specified error exponent.
The multiplicity is computed before imposing any auxiliary truncation. -/
structure Conclusions (S : ℝ → Finset τ) (f : τ → κ) (V I a e : ℝ) : Prop where
  fields : Expansion (fun X => ((S X).image f).card)
    (V / (2 * (Fintype.card Γ : ℝ)) * I) a e
  exceptions : Upper (fun X => (exceptional Γ (S X) f).card) e
  pairs : Upper (fun X => (offPairs (S X) (S X) f f (sameOrbit Γ)).card) e
  moments : ∀ j : ℕ, Expansion (fun X => moment (S X) f (j+1))
    ((Fintype.card Γ : ℝ) ^ j * (V / 2 * I)) a e

variable {Γ} {S S' : ℝ → Finset τ} {f : τ → κ} {V I a e b : ℝ}

theorem Conclusions.power (h : Conclusions Γ S f V I a e) (hb : 0 < b) :
    Conclusions Γ (fun X => S (X ^ (1 / b))) f V I (a / b) (e / b) :=
  ⟨h.fields.power hb, h.exceptions.power hb, h.pairs.power hb,
    fun j => (h.moments j).power hb⟩

theorem remove_cutoffs (Γ : Type*) [Group Γ] [Fintype Γ] [MulAction Γ τ]
    {U : ℕ} (hu : BoundedFibres f U)
    (hd : Upper (fun T => (S T \ S' T).card) e)
    (hp : Upper (fun T => (offPairs (S' T) (S' T) f f (sameOrbit Γ)).card) e) :
    Upper (fun T => (offPairs (S T) (S T) f f (sameOrbit Γ)).card) e := by
  have hd' := hd.mul (Nat.cast_nonneg U)
  apply ((hp.add hd').add hd').mono
  apply Eventually.of_forall
  intro T
  have h := offPairs_le hu hu (S T) (S' T) (S T) (S' T) (sameOrbit Γ)
  simpa only [Nat.cast_add, Nat.cast_mul, mul_comm (U : ℝ)] using (Nat.cast_le (α := ℝ)).mpr h

theorem free_orbits (symm : Symmetry Γ f) (he : 0 ≤ e)
    (hs : ∀ᶠ T in atTop, Complete (S T) f)
    (hp : Upper (fun T => (offPairs (S T) (S T) f f (sameOrbit Γ)).card) e) :
    Upper (fun T => (exceptional Γ (S T) f).card) e := by
  apply (hp.add (Upper.const (Nat.cast_nonneg (Fintype.card Γ * 2)) he)).mono
  filter_upwards [hs] with T hT
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (symm.exceptional_le hT)

theorem field_expansion {U : ℕ} (hu : BoundedFibres f U)
    (hs : ∀ᶠ T in atTop, Complete (S T) f)
    (hp : Expansion (fun T => (S T).card) (V / 2 * I) a e)
    (hb : Upper (fun T => (exceptional Γ (S T) f).card) e) :
    Expansion (fun T => ((S T).image f).card)
      (V / (2 * (Fintype.card Γ : ℝ)) * I) a e := by
  let k := (Fintype.card Γ : ℝ)
  have hk : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  rw [show V / (2 * k) * I = k⁻¹ * (V/2 * I) by field_simp]
  apply hp.approx
  apply ((hb.mul (show 0 ≤ (U : ℝ) + k by positivity)).mul (inv_nonneg.mpr hk.le)).mono
  filter_upwards [hs] with T hT
  have h := moment_discrepancy Γ hu hT 1
  change |moment (S T) f 1 - k ^ 1 * ((S T).image f).card| ≤ _ at h
  simp only [moment_one,pow_one] at h
  have hm := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hk.le)
  rw [abs_sub_comm, ← abs_of_pos (inv_pos.mpr hk), ← abs_mul] at hm
  rw [show k⁻¹ * (k * (((S T).image f).card : ℝ) - (S T).card) =
    ((S T).image f).card - k⁻¹ * (S T).card by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]] at hm
  simpa only [abs_of_pos (inv_pos.mpr hk)] using hm

theorem from_parameters {U : ℕ} (hu : BoundedFibres f U)
    (symm : Symmetry Γ f) (he : 0 ≤ e)
    (hs : ∀ᶠ T in atTop, Complete (S T) f)
    (hc : Expansion (fun T => (S T).card) (V / 2 * I) a e)
    (hd : Upper (fun T => (S T \ S' T).card) e)
    (hp : Upper (fun T => (offPairs (S' T) (S' T) f f (sameOrbit Γ)).card) e) :
    Conclusions Γ S f V I a e := by
  have h₁ := remove_cutoffs Γ hu hd hp
  have h₂ := free_orbits symm he hs h₁
  have h₃ := field_expansion hu hs hc h₂
  refine ⟨h₃,h₂,h₁,?_⟩
  intro j
  have hk : (Fintype.card Γ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [show (Fintype.card Γ : ℝ) ^ j * (V / 2 * I) =
      (Fintype.card Γ : ℝ) ^ (j+1) * (V / (2 * (Fintype.card Γ : ℝ)) * I) by
    rw [pow_succ]
    field_simp]
  apply h₃.approx
  apply (h₂.mul (show 0 ≤ (U : ℝ) ^ (j+1) + (Fintype.card Γ : ℝ) ^ (j+1)
    by positivity)).mono
  filter_upwards [hs] with T hT
  exact moment_discrepancy Γ hu hT _

end BeyondBox.SpecializationFields
