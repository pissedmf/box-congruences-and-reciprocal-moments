module

public import BeyondBox.SparseApplications.Blocks
public import BeyondBox.SparseApplications.Lift
public import BeyondBox.ArithmeticChart.Optimal

/-!
# Attainment of the coordinate and observation minima
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.BaseCase BeyondBox.Curves
open scoped Classical

namespace BeyondBox.SparseApplications

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {W : J → Type*} [∀ j, Fintype (W j)] {Λ : Finset (J → ℕ)}
  {p : ℕ} [Fact p.Prime] {P : ι → Poly p}

omit [DecidableEq ι] in
theorem coordinate_minimum (S : ι → Finset (ZMod p)) (h : Geometric.Nonconstant P) :
    ∃ j, 0 < (P j).natDegree ∧ ∀ i, 0 < (P i).natDegree →
      root (P j).natDegree (S j).card ≤ root (P i).natDegree (S i).card := by
  let I := univ.filter fun i => 0 < (P i).natDegree
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj,hm⟩ := exists_min_image I (fun r => root (P r).natDegree (S r).card)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨j,(mem_filter.mp hj).2,fun r hr => hm _ (mem_filter.mpr ⟨mem_univ _,hr⟩)⟩

namespace Weighted

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem observation_minimum (L : Layout ι W Λ) (S : Finset (Values W p))
    (h : Geometric.Nonconstant P) :
    ∃ c, 0 < (polynomial c P).natDegree ∧ ∀ f, 0 < (polynomial f P).natDegree →
      Curves.root (polynomial c P).natDegree (S.image (functional L c)).card ≤
      Curves.root (polynomial f P).natDegree (S.image (functional L f)).card := by
  let I := univ.filter fun c => 0 < (polynomial c P).natDegree
  obtain ⟨i,hi⟩ := h
  have he : polynomial (Pi.single i 1) P = P i := by
    rw [polynomial,sum_eq_single_of_mem i (mem_univ _)]
    · simp
    intro j _ hj
    simp [hj]
  obtain ⟨c,hc,hm⟩ := exists_min_image I (fun f =>
    Curves.root (polynomial f P).natDegree (S.image (functional L f)).card)
      ⟨Pi.single i 1,mem_filter.mpr ⟨mem_univ _,by rw [he]; exact hi⟩⟩
  exact ⟨c,(mem_filter.mp hc).2,fun f hf => hm _ (mem_filter.mpr ⟨mem_univ _,hf⟩)⟩

end Weighted

end BeyondBox.SparseApplications
