module

public import BeyondBox.BaseCase.Layout

/-!
# Presentations of the sparse systems used in the applications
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

def single (hw : Path.Window Λ) : Layout J (Singles J) Λ where
  b := id
  row _ := ()
  all := by
    constructor
    · intro x y h
      exact congrArg Sigma.fst h
    rintro ⟨i,⟨⟩⟩
    exact ⟨i,rfl⟩
  Γ := Λ
  window := hw
  support := by
    intro e he
    rwa [show blockDegrees id e = e by ext j; simp [blockDegrees]]

theorem presents_scalar (hw : Path.Window Λ) :
    (single hw).Presents (scalarFamily Λ) := by
  rintro p hp R ⟨G,hG⟩
  refine ⟨G,fun k y hy => ?_⟩
  obtain ⟨x,rfl,hx⟩ := (hG k y).mp hy
  exact ⟨x,fun i => rfl,hx⟩

def mixed (hd : 0 < d) : Layout (Fin d) (Mixed.One (Fin d)) (Mixed.support d) where
  b _ := ()
  row i := i
  all := by
    constructor
    · intro x y h
      exact congrArg (fun z : Σ _ : Unit, Fin d => z.2) h
    rintro ⟨⟨⟩,i⟩
    exact ⟨i,rfl⟩
  Γ := BoxMoments.Grid.simplex _ d
  window := BoxMoments.Grid.simplex_window hd
  support := by
    intro e he
    apply BoxMoments.Grid.mem_simplex.mpr
    simpa [blockDegrees] using BoxMoments.Grid.mem_simplex.mp he

theorem presents_mixed (hd : 0 < d) :
    (mixed hd).Presents (Mixed.family d) := by
  rintro p hp R ⟨Q,hQ,hR⟩
  refine ⟨Path.system Q,fun k y hy => ?_⟩
  obtain ⟨hx,hr⟩ := (hR k y).mp hy
  exact ⟨Curves.liftPoint (y ()),fun i => cast_lift _,
    Curves.good (fun P hP => BoxMoments.Grid.simplex_supported (hQ P hP)) hx hr⟩

end BeyondBox.BaseCase
