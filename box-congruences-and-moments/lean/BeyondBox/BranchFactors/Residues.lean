module

public import BeyondBox.BranchFactors.Haar
public import BeyondBox.BranchFactors.Valuation
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Actual p-adic residue classes realizing the finite quotient masses
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [hp : Fact p.Prime]

theorem valuation_nat (n : ℕ) :
    (n:ℤ_[p]).valuation = n.factorization p := by
  apply Int.ofNat_injective
  change ((n:ℤ_[p]).valuation:ℤ) = (n.factorization p:ℤ)
  rw [← PadicInt.valuation_coe,PadicInt.coe_natCast,Padic.valuation_natCast,
    Nat.factorization_def n hp.out]

def reducePair (p k : ℕ) [Fact p.Prime] :
    ℤ_[p] × ℤ_[p] →+ ZMod (p^k) × ZMod (p^k) :=
  (PadicInt.toZModPow k).toAddMonoidHom.prodMap (PadicInt.toZModPow k).toAddMonoidHom

theorem reducePair_surj (k : ℕ) : Function.Surjective (reducePair p k) := by
  rintro ⟨x,y⟩
  refine ⟨((x.val:ℤ_[p]),(y.val:ℤ_[p])),?_⟩
  change ((PadicInt.toZModPow k) (x.val:ℤ_[p]),
    (PadicInt.toZModPow k) (y.val:ℤ_[p])) = (x,y)
  rw [map_natCast,map_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem residue_eq (k : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow k x = PadicInt.toZModPow k y ↔ ‖x-y‖ ≤ radius p k := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow]
  exact ((x-y).norm_le_pow_iff_mem_span_pow k).symm

variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]

theorem reducePair_measurable (k : ℕ) (r : ZMod (p^k) × ZMod (p^k)) :
    MeasurableSet (reducePair p k ⁻¹' {r}) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := reducePair_surj k r
  have h : reducePair p k ⁻¹' {reducePair p k (a,b)} =
      {x : ℤ_[p] × ℤ_[p] | ‖x.1-a‖ ≤ radius p k ∧ ‖x.2-b‖ ≤ radius p k} := by
    ext x
    change (PadicInt.toZModPow k x.1,PadicInt.toZModPow k x.2) =
      (PadicInt.toZModPow k a,PadicInt.toZModPow k b) ↔ _
    rw [Prod.mk.injEq,residue_eq,residue_eq]
    rfl
  rw [h]
  exact (measurableSet_le (measurable_fst.sub measurable_const).norm measurable_const).inter
    (measurableSet_le (measurable_snd.sub measurable_const).norm measurable_const)

theorem projective_mass (μ : Measure (ℤ_[p] × ℤ_[p])) [IsProbabilityMeasure μ]
    [Measure.IsAddLeftInvariant μ] (k : ℕ) (a : ZMod (p^(k+1))) (vertical : Bool) :
    μ.real (reducePair p (k+1) ⁻¹' (unitLine a vertical : Set _)) =
      atLeast (p:ℝ) (k+1) :=
  line_mass μ k _ (reducePair_surj _) (reducePair_measurable _) a vertical

end BeyondBox.BranchFactors
