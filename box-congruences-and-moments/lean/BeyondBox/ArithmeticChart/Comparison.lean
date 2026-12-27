module

public import BeyondBox.ArithmeticChart.Lift
public import BeyondBox.BaseCase.Structured

/-!
# Grid, mixed, scalar and bounded-doubling estimates with the arithmetic discharged
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.Height BeyondBox.BaseCase
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {F : Family W} {d : ℕ}

open BoxMoments.Geometry

variable {pairs : Datum → Prop} {ε : ℝ}

theorem measured (L : Layout ι W Λ) (hV : Truncated pairs) (hm : L.Realizations pairs D d)
    (hd : Degree Λ d) (h : L.Presents F) (he : 0 < ε) :
    ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧ GridEstimate D F Λ ε k B (fun _ _ => True) := by
  obtain ⟨k,B,hB,hq⟩ := measured_grid hd L.decreasing_chart
    (L.normalized L.chart_presents hV hd.1 hm) he
  refine ⟨k,B,hB,?_⟩
  intro p hp g _ a s R hR E hE hsol
  obtain ⟨c,hc⟩ := L.compress h hR k
  exact hq p g trivial a s (L.chart.Pass c) ⟨c,rfl⟩ E hE
    (fun x hx => hc _ (hsol x hx))

theorem grid (hw : Path.Window Λ) (hd : Degree Λ d) (hV : Truncated pairs)
    (hm : (blocks W hw hd).Realizations pairs D d) (he : 0 < ε) :
    ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧
      GridEstimate D (BaseCase.equations (blocks W hw hd)) Λ ε k B (fun _ _ => True) :=
  measured (blocks W hw hd) hV hm hd (presents _) he

theorem mixed_estimate {U : Type*} [Fintype U] [DecidableEq U] (hd : 0 < d)
    (hV : Truncated pairs) (hm : (mixed hd).Realizations pairs (Mixed.One U) d)
    (he : 0 < ε) : ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧ Mixed.Estimate U d k ε B :=
  measured (mixed hd) hV hm (Mixed.degree_support hd) (presents_mixed hd) he

theorem scalar (hw : Path.Window Λ) (hd : Degree Λ d)
    (hV : Truncated pairs) (hm : (single hw).Realizations pairs D d)
    (he : 0 < ε) {C : J → ℝ} (hc : ∀ j, 0 ≤ C j) :
    ∃ (k : ℕ) (B : ℝ), ∀ (p : ℕ) [Fact p.Prime] (S : J → Finset ℤ),
      Enclosure D (singleSets p S) C → (∀ i, (S i).Nonempty) →
      (∀ i, Set.InjOn (fun x : ℤ => (x : ZMod p)) (S i)) →
      Sparse.Comparison p S Λ k (B * (BoxMoments.box S).card ^ ε) := by
  obtain ⟨k,B,hB,h₁⟩ := measured (single hw) hV hm hd (presents_scalar hw) he
  exact ⟨k,B * overhead D C ε,fun _ _ _ h hn hi =>
    Sparse.comparison hB he.le hc h₁ h hn hi⟩

open scoped Pointwise

theorem to_doubling {U : Type*} {p : ℕ} [Fact p.Prime] [i : DecidableEq (U → ZMod p)]
    {S : Finset (U → ZMod p)} {K : ℝ} (h : ((S + S).card : ℝ) ≤ K * S.card) :
    Doubling S K := by
  have hi : i = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst i
  exact h

theorem structured (hw : Path.Window Λ) (hd : Degree Λ d) (hV : Truncated pairs)
    (hm : (blocks W hw hd).Realizations pairs D d) (he : 0 < ε)
    {C : J → ℝ} {K : ℝ} (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D W C K) :
    SetEstimate W Λ (BaseCase.equations (blocks W hw hd)) K ε :=
  transfer he hc h (grid hw hd hV hm he)

end BeyondBox.ArithmeticChart
