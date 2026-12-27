module

public import BeyondBox.ArithmeticChart.Comparison
public import BeyondBox.Mixed.Count

/-!
# Norm levels on whole digit boxes and bounded-doubling sets
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.Sparse BeyondBox.BaseCase BeyondBox.Curves
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {U : Type*} [Fintype U] [DecidableEq U] {d : ℕ}
  {pairs : Datum → Prop} {K C ε : ℝ}

theorem norm_grid (hd : 0 < d) (hV : Truncated pairs)
    (hm : (mixed hd).Realizations pairs (Mixed.One U) d) (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p))
      (t : ZMod p), Squarefree f → f.natDegree = d → t ≠ 0 →
      ∀ (s : Widths U) (a : (U → ℤ) →+ (Fin d → ZMod p)) (b : Fin d → ZMod p)
        (E : Finset (U → ℤ)), E ⊆ s.grid →
      (∀ x ∈ E, Mixed.geometric f (a x + b) = algebraMap (ZMod p) (Closure p) t) →
      (E.card : ℝ) ≤ A * (s.grid.card : ℝ)^ε * phi s.grid (fun x => a x + b) (Mixed.price d) := by
  obtain ⟨k,A,hA,h⟩ := mixed_estimate hd hV hm he
  exact ⟨A,hA,fun _ _ _ _ hs hf ht => Mixed.multiset h hs hf ht⟩

theorem norm_set (hd : 0 < d) (hV : Truncated pairs)
    (hm : (mixed hd).Realizations pairs (Mixed.One U) d) (he : 0 < ε) (hc : 0 ≤ C)
    (h : ProgressionCover (Mixed.One U) (Mixed.One (Fin d)) (fun _ => C) K) :
    ∃ B : ℝ, ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p))
      (t : ZMod p), Squarefree f → f.natDegree = d → t ≠ 0 →
      ∀ (S : Finset (Fin d → ZMod p)), S.Nonempty → Doubling S K →
      ∀ E ⊆ S, (∀ x ∈ E, Mixed.geometric f x = algebraMap (ZMod p) (Closure p) t) →
      (E.card : ℝ) ≤ B * (S.card : ℝ)^ε * phi S id (Mixed.price d) := by
  obtain ⟨k,A,hA,ha⟩ := mixed_estimate hd hV hm he
  refine ⟨A * overhead (Mixed.One U) (fun _ => C) ε,?_⟩
  intro p hp f t hs hf ht S hn hd'
  obtain ⟨g⟩ := h p (fun _ => S) (fun _ => hn) (fun _ => hd')
  exact Mixed.set ha hA he.le hc hs hf ht S hn g

end BeyondBox.ArithmeticChart
