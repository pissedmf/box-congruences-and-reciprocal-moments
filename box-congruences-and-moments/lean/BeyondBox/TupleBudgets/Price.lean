module

public import BeyondBox.TupleBudgets.Rounding

/-!
# Separate sieve tolerances for the distinguished and remaining factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

variable {ι : Type*} [Fintype ι]

/-- A modulus with no active bands is allowed to have width one. -/
theorem no_tests (D : Plan) (K : ℕ) (h : D.L = fun _ => ∅)
    (he : D.extra = ∅) (hw : 1 ≤ SieveBox.width D) (hj : D.j ≠ 0) :
    D.Accuracy K 3 := by
  constructor
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · simp [h]
    · simp
  intro A _
  have hb : (D.interval A).band = ∅ := by
    let : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
    ext p
    simp [BandPlan.interval,forbidden,h]
  have hx : (D.interval A).cost = 2 := by
    rw [SieveInterval.cost,hb]
    simp [BandPlan.interval,he,brunError,hj]
  rw [hx]
  unfold SieveBox.width at hw
  let : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
  have hh : univ.biUnion D.L = ∅ := by ext j; simp [h]
  rw [hh,card_empty,pow_zero,mul_one]
  linarith

theorem enlarge_accuracy {D : Plan} {K : ℕ} {ε : ℝ} (h : D.Accuracy K ε) (he : ε ≤ 3) :
    D.Accuracy K 3 := by
  refine ⟨h.bands, fun A hA => (h.rounding A hA).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (by exact_mod_cast D.ordered)))
    (by positivity)

def coefficient (K : ℕ) : ℝ := 2 ^ (Fintype.card Lists * (K-1) + 1)

def totalPrice (D : Box ι) (K c : ℕ) (U W ε : ℝ) : ℝ :=
  (coefficient K + 3) ^ Fintype.card ι *
    (U * (coefficient K * D.saving c + ε) + W * (coefficient K + ε))

theorem pattern_cost (D : Box ι) (K c : ℕ) {U W ε : ℝ}
    (hU : 0 ≤ U) (hW : 0 ≤ W)
    (ha : D.large.Accuracy K ε) (hb : ∀ i, (D.rest i).Accuracy K 3) :
    patternCost (D.search K) D.component U W c ≤
      D.size * D.fair K * totalPrice D K c U W ε := by
  have hs : 0 ≤ D.saving c := ((D.large.interval ∅).primeSaving_pos c).le
  have ho := prod_le_prod₀ (s := univ)
    (fun i _ => (D.rest i).totalUpper_nonneg K zero_le_one)
    (fun i _ => (D.rest i).totalUpper_bound K zero_le_one (hb i))
  rw [D.pattern_cost]
  refine (mul_le_mul ho (add_le_add
    (mul_le_mul_of_nonneg_left (D.large.totalUpper_bound K hs ha) hU)
    (mul_le_mul_of_nonneg_left (D.large.totalUpper_bound K zero_le_one ha) hW))
    (add_nonneg (mul_nonneg hU (D.large.totalUpper_nonneg K hs))
      (mul_nonneg hW (D.large.totalUpper_nonneg K zero_le_one)))
    ((prod_nonneg (fun i _ => (D.rest i).totalUpper_nonneg K zero_le_one)).trans ho)).trans_eq ?_
  simp only [BandPlan.budget,totalPrice,coefficient,SieveBox.size,SieveBox.fair,
    SieveBox.width,mul_one,prod_mul_distrib,prod_const,card_univ]
  ring

theorem pattern_saving (D : Box ι) (K c : ℕ) {U W ε L η : ℝ}
    (hU : 0 ≤ U) (hW : 0 ≤ W) (hL : 0 < L)
    (ha : D.large.Accuracy K ε) (hb : ∀ i, (D.rest i).Accuracy K 3)
    (hr : D.shareFor K (Sum.inr : Fin 4 → Lists) ≤ L ^ (-(3*η/4)))
    (ht : totalPrice D K c U W ε ≤ L^(η/4)) :
    patternCost (D.search K) D.component U W c ≤
      D.size * D.shareFor K (Sum.inl : Fin 4 → Lists) * L ^ (-(η/2)) := by
  have hn := D.share_nonneg K (Sum.inr : Fin 4 → Lists)
  have hh := (mul_le_mul_of_nonneg_left ht hn).trans
    (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hL.le _))
  rw [← Real.rpow_add hL,show -(3*η/4) + η/4 = -(η/2) by ring] at hh
  refine (pattern_cost D K c hU hW ha hb).trans ?_
  rw [D.split_shares, ← mul_assoc, mul_assoc _ (D.shareFor K Sum.inr)]
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg D.size_nonneg (D.share_nonneg _ _))

end BeyondBox.TupleBudgets
