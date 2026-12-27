module

public import BeyondBox.ArithmeticChart.Scalar
public import BeyondBox.Curves.Scalar

/-!
# Uniform comparison on scalar residue sets
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.Sparse BeyondBox.BaseCase
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {pairs : Datum → Prop} {C : ι → ℝ} {K ε : ℝ}
  {Λ : Finset (ι → ℕ)} {d : ℕ}

theorem scalar_residues (hw : Path.Window Λ) (hd : Degree Λ d)
    (hV : Truncated pairs) (hm : (single hw).Realizations pairs D d)
    (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D (Singles ι) C K) (he : 0 < ε) :
    ∃ (k : ℕ) (B : ℝ), ∀ (p : ℕ) [Fact p.Prime] (S : ι → Finset (ZMod p)),
      (∀ i, (S i).Nonempty) → (∀ i, smallDoubling (S i) K) →
      Comparison p (fun i => lifts (S i)) Λ k (B * ((box S).card : ℝ)^ε) := by
  obtain ⟨k,B,hB⟩ := scalar hw hd hV hm he hc
  refine ⟨k,B,?_⟩
  intro p hp S hn hs
  have hn' (i : ι) : (lifts (S i)).Nonempty := (hn i).image _
  have ht (i : ι) : smallDoubling (residueSet p (lifts (S i))) K := by
    rw [residue_lifts]; exact hs i
  have hn'' (i : ι) : (singleSets p (fun i => lifts (S i)) i).Nonempty := (hn' i).image _
  obtain ⟨g⟩ := h p _ hn'' (fun i => doubling_row _ i (ht i))
  have hh := hB p (fun i => lifts (S i)) g hn' (fun i => lifts_inj (S i))
  have heq : (box fun i => lifts (S i)).card = (box S).card := by simp [card_box]
  rwa [heq] at hh

/-- If every monomial fits, the entire product of flat factors can be
taken equal to one. -/
theorem fitted (hw : Path.Window Λ) (hd : Degree Λ d)
    (hV : Truncated pairs) (hm : (single hw).Realizations pairs D d)
    (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D (Singles ι) C K) (he : 0 < ε) :
    ∃ (k : ℕ) (B : ℝ), ∀ (p : ℕ) [Fact p.Prime] (S : ι → Finset (ZMod p)),
      (∀ i, (S i).Nonempty) → (∀ i, smallDoubling (S i) K) →
      Path.Fits Λ (Curves.lengths S) p →
      ∀ (F : Curves.Equations ι p), (∀ P ∈ F, Grid.Supported Λ P) →
      ∀ E ⊆ box S, (∀ x ∈ E, Curves.Root F x) → (∀ x ∈ E, Curves.Rigid F k x) →
        (E.card : ℝ) ≤ B * ((box S).card : ℝ)^ε := by
  obtain ⟨k,B,hB⟩ := scalar_residues hw hd hV hm hc h he
  exact ⟨k,B,fun p _ S hn hs hl _ => Curves.scalar (hB p S hn hs) hn hl⟩

end BeyondBox.ArithmeticChart
