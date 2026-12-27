module

public import BeyondBox.LocalTitchmarsh.Series
public import BeyondBox.SiftTuples.Tail
public import Mathlib.Tactic.FieldSimp

/-!
# Identification of the singular series with the product of local expectations
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.SiftTuples

theorem freeFactor_local {p : ℕ} (hp : p.Prime) (k : ℕ) :
    freeFactor (k - 1) p = seriesFactor .regular p k := by
  rw [freeFactor_eq _ hp.one_lt, seriesFactor]
  simp only [div_eq_mul_inv]
  ring

private theorem finite_weight (S : Finset ℕ) (f : ℕ → ℝ) :
    Multipliable (fun p => if p ∈ S then f p else 1) ∧
    (∏' p, if p ∈ S then f p else 1) = ∏ p ∈ S, f p := by
  have he (p) (hp : p ∉ S) : (if p ∈ S then f p else 1) = 1 := ite_eq_right hp
  refine ⟨multipliable_of_ne_finset_one he, ?_⟩
  rw [tprod_eq_prod he]
  exact prod_congr rfl fun p hp => ite_eq_left hp

/-- The exact same constant is used by the model proof and the dyadic mean estimates. -/
theorem series_eq {q : ℕ} {s : ℤ} (hq : 0 < q) (hs : 0 < s.natAbs) (k : ℕ) :
    series k s.natAbs q = singularSeries q s k := by
  unfold series singularSeries
  split
  next h =>
    let f (p : ℕ) := if p ∈ q.primeFactors then goodWeight p else 1
    let g (p : ℕ) := if p ∈ s.natAbs.primeFactors then (1 - (p : ℝ)⁻¹) ^ (k - 1) else 1
    let a := aboveFactor (k - 1) 1 (fun t => ¬t ∣ q * s.natAbs)
    have hf : Multipliable f ∧ (∏' p, f p) = qFactor q := by
      rw [qFactor_eq]
      exact finite_weight _ goodWeight
    have hg : Multipliable g ∧ (∏' p, g p) = shiftFactor k s.natAbs :=
      finite_weight _ (fun p => (1 - (p : ℝ)⁻¹) ^ (k - 1))
    have ha : Multipliable a := (product_tail _ (by decide : 0 < 1) _).2.1
    have he (p : ℕ) : singularFactor q s k p = f p * g p * a p := by
      by_cases hp : p.Prime
      · have hcop (h₁ : p ∣ q) : ¬p ∣ s.natAbs := fun h₂ =>
          Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h₁, h₂⟩ h
        simp only [singularFactor, hp, ite_true, f, g, a, aboveFactor, hp.one_lt,
          Nat.mem_primeFactors_of_ne_zero hq.ne', Nat.mem_primeFactors_of_ne_zero hs.ne',
          hp.dvd_mul, true_and, kind, Int.natCast_dvd]
        by_cases h₁ : p ∣ q
        · simp [h₁, hcop h₁, seriesFactor]
        by_cases h₂ : p ∣ s.natAbs
        · simp [h₁, h₂, seriesFactor, one_div]
        · simp [h₁, h₂, freeFactor_local hp]
      · simp [singularFactor, hp, f, g, Nat.mem_primeFactors, a, aboveFactor]
    simp_rw [he]
    rw [(hf.1.mul hg.1).tprod_mul ha, hf.1.tprod_mul hg.1, hf.2, hg.2]
  · rfl

end BeyondBox.LocalTitchmarsh
