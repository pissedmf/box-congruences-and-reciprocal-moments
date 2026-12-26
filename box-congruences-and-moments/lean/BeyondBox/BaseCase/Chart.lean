module

public import BeyondBox.BaseCase.Conclusion
public import BeyondBox.Specialization.Conclusion

/-!
# The universal chart of equations and tests

Use the finite list of integral path obstruction tests of the original
Box formalization. The only reindexing is that of the parameters and
measured blocks.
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

open Specialization MvPolynomial Systems

abbrev Coord := Fin (Fintype.card (Entries L.Γ))

def names : Entries L.Γ ≃ L.Coord := Fintype.equivFin _

def symbols : Witness.Vars L.Γ → L.Coord ⊕ Sigma W :=
  Sum.map L.names (fun i => ⟨L.b i,L.row i⟩)

def polynomial (j : L.Γ) : Witness.Base L.Γ :=
  Cluster.value (fun k => X (Sum.inl k)) j (fun i => X (Sum.inr i))

abbrev chart : Chart W where
  Param := L.Coord
  eqs := univ.image (fun j => rename L.symbols (L.polynomial j))
  tests k := (Witness.tests L.Γ k).image (rename L.symbols)

def decode {A : Type*} (c : L.chart.Param → A) : Entries L.Γ → A :=
  fun i => c (L.names i)

omit [Fintype J] [∀ j, Fintype (W j)] [Fact p.Prime] in
theorem evaluation (c : L.chart.Param → ZMod p) (s : Values W p) (P : Witness.Base L.Γ) :
    L.chart.atPoint c s (rename L.symbols P) = Cluster.params (L.decode c) (L.read s) P := by
  rw [Chart.atPoint,eval₂Hom_rename,Cluster.params]
  congr 2
  funext i
  cases i <;> rfl

omit [Fintype J] [∀ j, Fintype (W j)] [Fact p.Prime] in
theorem equation (c : L.chart.Param → ZMod p) (s : Values W p) (j : L.Γ) :
    L.chart.atPoint c s (rename L.symbols (L.polynomial j)) =
      Cluster.value (L.decode c) j (L.read s) := by
  rw [L.evaluation,polynomial,Cluster.map_value]
  have hc : (Cluster.params (L.decode c) (L.read s)) ∘ (fun k => X (Sum.inl k)) = L.decode c :=
    funext (Cluster.param_coeff _ _)
  have hx : (Cluster.params (L.decode c) (L.read s)) ∘ (fun k => X (Sum.inr k)) = L.read s :=
    funext (Cluster.param_point _ _)
  rw [hc,hx]

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem pass (c : L.chart.Param → ZMod p) (s : Values W p) :
    L.chart.Pass c K s ↔ (∀ j, Cluster.value (L.decode c) j (L.read s) = 0) ∧
      ∃ B ∈ Witness.tests L.Γ K, Cluster.params (L.decode c) (L.read s) B ≠ 0 := by
  constructor
  · rintro ⟨h,P,hP,hU⟩
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hP
    exact ⟨fun j => (L.equation c s j).symm.trans (h _ (mem_image_of_mem _ (mem_univ j))),
      B,hB,by rw [← L.evaluation];exact hU.ne_zero⟩
  rintro ⟨h,B,hB,hU⟩
  refine ⟨?_,rename L.symbols B,mem_image_of_mem _ hB,?_⟩
  · intro P hP
    obtain ⟨j,_,rfl⟩ := mem_image.mp hP
    exact (L.equation c s j).trans (h j)
  rw [L.evaluation]
  exact isUnit_iff_ne_zero.mpr hU

end Layout

end BeyondBox.BaseCase
