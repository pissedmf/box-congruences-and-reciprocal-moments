module

public import BeyondBox.BaseCase.Layouts

/-!
# Expanding the support of an arbitrary vector-block system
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

def expanded (W : J → Type*) [∀ j, Fintype (W j)] (Λ : Finset (J → ℕ)) (d : ℕ) :=
  (BoxMoments.Grid.simplex (Σ j, W j) d).filter fun e => blockDegrees Sigma.fst e ∈ Λ

omit [DecidableEq ι] in
theorem total (b : ι → J) (e : ι → ℕ) : ∑ j, blockDegrees b e j = ∑ i, e i := by
  simp only [blockDegrees]
  rw [sum_comm]
  simp

theorem mem_expanded (hd : Degree Λ d) {e : (Σ j, W j) → ℕ} :
    e ∈ expanded W Λ d ↔ blockDegrees Sigma.fst e ∈ Λ := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact BoxMoments.Grid.mem_simplex.mpr (by simpa [total] using hd.2.1 _ h)

def blocks (W : J → Type*) [∀ j, Fintype (W j)] (hw : Path.Window Λ) (hd : Degree Λ d) :
    Layout (Σ j, W j) W Λ where
  b := Sigma.fst
  row := Sigma.snd
  all := Function.bijective_id
  Γ := expanded W Λ d
  window := by
    constructor
    · intro e he f hf
      apply (mem_expanded hd).mpr
      refine hw.down _ ((mem_expanded hd).mp he) _ (fun j => sum_le_sum fun i _ => ?_)
      split
      · exact hf i
      exact le_rfl
    intro i
    apply (mem_expanded hd).mpr
    suffices blockDegrees Sigma.fst (Pi.single i 1) = Pi.single i.1 1 by
      rw [this]
      exact hw.axes _
    funext j
    rw [blockDegrees,sum_eq_single i]
    · simp [Pi.single_apply,eq_comm]
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    simp
  support _ h := (mem_expanded hd).mp h

/-- The full multivariate predicate using coefficient lists, polynomial
identities and rigidity over the algebraic closure. -/
def equations (L : Layout ι W Λ) : Family W :=
  fun p _ R => ∃ Q : Curves.Equations ι p, (∀ P ∈ Q, BoxMoments.Grid.Supported L.Γ P) ∧
    ∀ k y, R k y ↔ Curves.Root Q (L.read y) ∧ Curves.Rigid Q k (L.read y)

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem presents (L : Layout ι W Λ) : L.Presents (equations L) := by
  rintro p hp R ⟨Q,hQ,hR⟩
  refine ⟨Path.system Q,fun k y hy => ?_⟩
  obtain ⟨hx,hr⟩ := (hR k y).mp hy
  exact ⟨Curves.liftPoint (L.read y),fun i => cast_lift _,Curves.good hQ hx hr⟩

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem decreasing (L : Layout ι W Λ) : Decreasing (equations L) := by
  rintro p hp R ⟨Q,hQ,hR⟩ k l hkl y h
  obtain ⟨hx,hr⟩ := (hR l y).mp h
  exact (hR _ _).mpr ⟨hx,fun f hf => hr f ⟨fun i => (hf.1 i).trans hkl,hf.2⟩⟩

end BeyondBox.BaseCase
