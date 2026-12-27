module

public import BeyondBox.PowerJets.Chart
public import BeyondBox.ModularMoment.Application

/-!
# The critical power-sum chart and the weighted modular estimate
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.MomentGeometry BeyondBox.ModularMoment
open scoped Classical

namespace BeyondBox.PowerJets

open scoped Pointwise

variable {t : ℕ} {k : Fin t → ℕ}

/-- The chart premise for the critical power-sum fibre. Neither the
criterion nor the resolution input refers to any power-sum morphism. -/
theorem genericInput (ht : 0 < t) (hk : ∀ j, 0 < k j) (hs : StrictMono k)
    (dw : DavidsonWooley k) (criterion : JetCriterion (Fin (∑ j, k j)))
    (resolve : ResolutionInput (Fin (∑ j, k j))) : GenericInput k := by
  have hn := product_ne ht hk
  have hlc : LogCanonical (product k) :=
    product_lc criterion (powers_flat dw ht hk hs) hn
  intro L _ _ f hf
  have h : along f (product k) ≠ 0 := by
    rw [product_along]
    exact prod_ne_zero_iff.mpr fun j _ => hf j
  obtain ⟨W,hw⟩ := resolve _ hn (product_homogeneous k) hlc L f h
  rw [← product_along k f]
  exact W.chart h hw

/-- The existing uniform-in-order bound with its geometric premise supplied
by the jet argument. The comparison models and truncated Vojta remain inputs. -/
theorem modular {ε C₀ : ℝ} {pairs : Datum → Prop} (he : 0 < ε)
    (ht : 0 < t) (hk : ∀ j, 0 < k j) (hs : StrictMono k)
    (dw : DavidsonWooley k) (criterion : JetCriterion (Fin (∑ j, k j)))
    (resolve : ResolutionInput (Fin (∑ j, k j))) (V : Truncated pairs)
    (small : SmallModels pairs k C₀) (large : LargeInput pairs k C₀) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
      A.Nonempty → ((A+A).card:ℝ) ≤ C₀ * A.card → ∀ (w : A → ℂ) (s : ℕ),
      moment k (fun x : A => (x:ZMod p)) w s ≤
        L * (A.card:ℝ)^ε * (∏ j, max 1 ((A.card:ℝ)^k j / p)) *
          (A.card:ℝ)^(s - ∑ j, k j) * twoNorm univ w ^ (2*s) :=
  ModularMoment.modular k he (genericInput ht hk hs dw criterion resolve)
    (model_regular he hk ht V small large)

end BeyondBox.PowerJets
