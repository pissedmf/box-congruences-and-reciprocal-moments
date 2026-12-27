module

public import BeyondBox.SparseApplications.Weighted

/-!
# Counting full digit multiplicities with distinct observed values
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.BaseCase BeyondBox.Curves
open scoped Classical

namespace BeyondBox.SparseApplications

namespace Weighted

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype J] [DecidableEq J] {W : J → Type*} [∀ j, Fintype (W j)]
  {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  {Λ : Finset (J → ℕ)} {d : ℕ} {ε : ℝ} {L : Layout ι W Λ}

theorem digits (r : ℕ) (hε : 0 ≤ ε)
    (h : ∀ i : Fin d, DigitInput L D (i.val+1) ε) :
    ∃ B : ℝ, ∀ (p : ℕ) [Fact p.Prime] (s : ∀ j, Widths (D j))
      (a : Maps D W p) (b : Values W p) (F : Equations ι p), CurveData F d r →
      (∀ Q ∈ F, BoxMoments.Grid.Supported L.Γ Q) → ∀ E ⊆ productGrid s,
      (∀ x ∈ E, Root F (L.read (observe a b x))) → ∀ θ, Admissible Λ θ →
      ∀ P, Geometric.OnePlace (geometricPoints F) P →
      ∀ c, 0 < (polynomial c P).natDegree →
        (E.card : ℝ) ≤ B * volumeOf s^ε * flatProduct s a θ *
          Curves.root (polynomial c P).natDegree
            ((Fintype.piFinset (support s a b)).image (functional L c)).card := by
  choose k A ha ht using fun i => digit_tuples hε (h i)
  refine ⟨constant k A (Fintype.card ι) r (doubling D),?_⟩
  intro p hp s a b F C hf E hE hz θ hθ P hP c hc
  have hs (j) : (support s a b j).Nonempty := (s j).grid_nonempty.image _
  have hK : 0 ≤ doubling D := prod_nonneg fun _ _ => by positivity
  simpa only [Fintype.card_coe] using
    bound C hP hf k A ha hK (volume_pos s) (flat_one s a θ) hε _
      (nonempty hs) (digit_doubling s a b) (observe a b ∘ (Subtype.val : E → Digits D))
      (fun x => support_mem a b (hE x.property)) (fun x => hz x.val x.property)
      (digit_mass L a b θ hE) (fun i => ht i p s a b E hE θ hθ) c hc

omit [Nonempty ι] in
theorem digit_input {e k : ℕ} {A : ℝ}
    (h : GridEstimate (repeatBlock (Fin e) D) (equations (layout (Fin e) L))
      (copies (Fin e) Λ) ε k A (fun _ _ => True)) :
    DigitInput L D e ε := ⟨k,A,h⟩

end Weighted

end BeyondBox.SparseApplications
