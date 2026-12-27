module

public import BeyondBox.ProgressionShift.Burgess
public import BeyondBox.ArithmeticChart.Energy

/-!
# The quarter threshold from the progression fibre hypotheses
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProgressionShift

open BoxMoments BoxMoments.Geometry BeyondBox.Sparse BeyondBox.BaseCase
open BeyondBox.ArithmeticChart

theorem quarter_threshold {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Fin 2 → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {models : Datum → Prop} {C : Fin 2 → ℝ}
    (hV : Truncated models)
    (hm : (single (rect_window (Fin 2))).Realizations models D (Fintype.card (Fin 2) + 1))
    (hc : ∀ i, 0 ≤ C i)
    (h : ProgressionCover D (Singles (Fin 2)) C (2 ^ Fintype.card ι * 4))
    (hw : CompleteMoment) {δ : ℝ} (hδ : 0 < δ) : Cancellation ι δ :=
  burgess (fun _ he => ArithmeticChart.energy hV hm hc h he) hw hδ

end BeyondBox.ProgressionShift
