module

public import BeyondBox.BaseCase.Compression

/-!
# From fixed pairs and model data to all measured polynomial systems
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BeyondBox.Sparse BeyondBox.Height
open scoped Classical

namespace BeyondBox.BaseCase

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {F : Family W} {K N d r : ℕ} {α δ σ C : ℝ}
  {p : ℕ} [Fact p.Prime]

namespace Layout

variable (L : Layout ι W Λ)

open Geometry

variable {pairs : Datum → Prop} {ε : ℝ}

theorem measured (hV : Truncated pairs) (hm : L.Realizations pairs D d)
    (A : L.chart.Arithmetic D) (hd : Degree Λ d) (h : L.Presents F) (he : 0 < ε) :
    ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧ GridEstimate D F Λ ε k B (fun _ _ => True) := by
  obtain ⟨k,B,hB,hq⟩ := Specialization.Chart.measured_grid A hd L.decreasing_chart
    (L.normalized L.chart_presents hV hd.1 hm) he
  refine ⟨k,B,hB,?_⟩
  intro p hp g _ a s R hR E hE hsol
  obtain ⟨c,hc⟩ := L.compress h hR k
  exact hq p g trivial a s (L.chart.Pass c) ⟨c,rfl⟩ E hE
    (fun x hx => hc _ (hsol x hx))

end Layout

open Geometry

variable {pairs : Datum → Prop} {ε : ℝ}

theorem grid (hw : Path.Window Λ) (hd : Degree Λ d) (hV : Truncated pairs)
    (hm : (blocks W hw hd).Realizations pairs D d)
    (A : (blocks W hw hd).chart.Arithmetic D) (he : 0 < ε) :
    ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧
      GridEstimate D (equations (blocks W hw hd)) Λ ε k B (fun _ _ => True) :=
  (blocks W hw hd).measured hV hm A hd (presents _) he

theorem mixed_estimate {U : Type*} [Fintype U] [DecidableEq U] (hd : 0 < d)
    (hV : Truncated pairs) (hm : (mixed hd).Realizations pairs (Mixed.One U) d)
    (A : (mixed hd).chart.Arithmetic (Mixed.One U)) (he : 0 < ε) :
    ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧ Mixed.Estimate U d k ε B :=
  (mixed hd).measured hV hm A (Mixed.degree_support hd) (presents_mixed hd) he

theorem scalar (hw : Path.Window Λ) (hd : Degree Λ d)
    (hV : Truncated pairs) (hm : (single hw).Realizations pairs D d)
    (A : (single hw).chart.Arithmetic D) (he : 0 < ε) {C : J → ℝ} (hc : ∀ j, 0 ≤ C j) :
    ∃ (k : ℕ) (B : ℝ), ∀ (p : ℕ) [Fact p.Prime] (S : J → Finset ℤ),
      Enclosure D (singleSets p S) C → (∀ i, (S i).Nonempty) →
      (∀ i, Set.InjOn (fun x : ℤ => (x : ZMod p)) (S i)) →
      Sparse.Comparison p S Λ k (B * (BoxMoments.box S).card ^ ε) := by
  obtain ⟨k,B,hB,h₁⟩ := (single hw).measured hV hm A hd (presents_scalar hw) he
  exact ⟨k,B * overhead D C ε,fun _ _ _ h hn hi =>
    Sparse.comparison hB he.le hc h₁ h hn hi⟩

end BeyondBox.BaseCase
