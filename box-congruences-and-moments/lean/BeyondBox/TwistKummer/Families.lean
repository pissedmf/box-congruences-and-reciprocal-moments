module

public import BeyondBox.TwistKummer.Component
public import BeyondBox.TwistKummer.Packing

/-!
# Assembly of the fixed exceptional curves
-/

@[expose] public section

noncomputable section

open Finset Real BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.TwistKummer

variable {E : Type*} [AddCommGroup E] {e : Evaluation E}
  {I D Γ : Type*} {f : ℚ → ℚ} {ρ : ℝ} {proper : Set (Kummer f) → Prop}

/-- The geometric decomposition is independent of the height budget.
The second clause is normalization of the reduced one-dimensional
fiber product, away from finitely many exceptional base values. -/
structure Curves (Γ I : Type*) (proper : Set (Kummer f) → Prop) where
  curve : Γ → Curve f
  split : ∀ Z, proper Z → ∃ s : Finset ℚ, ∃ u : Finset Γ, ∀ p ∈ Z,
    p.u ∈ s ∨ p.v ∈ s ∨ ∃ j ∈ u, p ∈ (curve j).points
  normalize : ∀ a : I → Γ, ∃ s : Finset ℚ, ∃ L : Finset (Component f I),
    ∀ p ∈ Fiber (curve ∘ a), p.anchor ∉ s → ∃ C ∈ L, ∃ q, C.point q = p

/-- Mordell–Weil and the positive definite height pairing on a fixed
twist give a finite union of lattices for each ordered tuple. -/
def FixedTwists (f : ℚ → ℚ) (I : Type*) : Prop :=
  ∀ d : ℤ, Nonempty (LatticeCode Within {p : Points f I | p.d = d})

theorem fixed_coordinate (mw : FixedTwists f I) {read : Points f I → D}
    (hr : 0 < ρ) (x : ℚ) :
    Sparse read Within ρ {p | ∃ i, p.x i = x} := by
  by_cases h : ∃ p : Points f I, ∃ i, p.x i = x
  · obtain ⟨p, i, hi⟩ := h
    obtain ⟨L⟩ := mw p.d
    refine (L.sparse hr).via (fun _ ↦ ()) (fun q r ↦ q = r) ?_ ?_
    · rintro b _ q ⟨j, hj⟩ hq
      exact ⟨q, q.same_twist p (i := j) (j := i) (hj.trans hi.symm), hq, rfl⟩
    · exact fun _ _ _ hq hr _ ↦ congrArg read (hq.trans hr.symm)
  · apply Sparse.empty.mono
    rintro p ⟨i, hi⟩
    exact (h ⟨p, i, hi⟩).elim

variable [Nonempty I] [Fintype I] {A B : ℤ} {positive : Bool}
  {label : Points (cubic A B) I → D} {exception : Set (Kummer (cubic A B)) → Prop}

theorem Curves.fiber_capture (G : Curves Γ I exception) (hn : NoLine A B)
    (hj : JacobianInput e (cubic A B) I) (hr : 0 < ρ) (a : I → Γ) :
    Captured label Within ρ (Valid e positive) (Uses (positive := positive) (e := e))
      {p | p.view ∈ Fiber (G.curve ∘ a)} := by
  obtain ⟨s, L, hcov⟩ := G.normalize a
  let U := {p : View (cubic A B) I | p ∈ Fiber (G.curve ∘ a) ∧ p.anchor ∈ s}
  have hu : Sparse label Within ρ {p | p.view ∈ U} := by
    have h' : Sparse id (fun _ _ ↦ True) ρ U :=
      Sparse.finite hr.le (finite_over (G.curve ∘ a) s)
    refine h'.via Points.orientation (fun p q ↦ q = p.view) ?_ ?_
    · exact fun _ _ p hp _ ↦ ⟨p.view, hp, trivial, rfl⟩
    · intro p q r hp hq ho
      exact congrArg label (p.eq_of_projects q (congrArg View.face (hp.symm.trans hq)) ho)
  have hrest := Captured.family (s := L) (L := fun C ↦ C.Above Set.univ)
    (fun C _ ↦ C.capture (label := label) (positive := positive) hn hj hr)
  apply ((Captured.cost hu).union hrest).mono
  intro p hp
  by_cases hx : p.view.anchor ∈ s
  · exact Or.inl ⟨hp, hx⟩
  · obtain ⟨C, hc, q, hq⟩ := hcov _ hp hx
    exact Or.inr ⟨C, hc, q, Set.mem_univ _, hq⟩

/-- If every pair avoids the repelling open, either one of the x
coordinates is fixed or one of finitely many fiber products contains
the whole tuple. -/
theorem Curves.capture (G : Curves Γ I exception) (hn : NoLine A B)
    (hj : JacobianInput e (cubic A B) I) (mw : FixedTwists (cubic A B) I)
    (hr : 0 < ρ) {Z} (hz : exception Z) :
    Captured label Within ρ (Valid e positive) (Uses (positive := positive) (e := e))
      {p | ∀ i, p.project i ∈ Z} := by
  obtain ⟨s, u, hcov⟩ := G.split Z hz
  have hfixed := Sparse.family (u := s) (L := fun x ↦
    {p : Points (cubic A B) I | ∃ i, p.x i = x})
    (fun x _ ↦ fixed_coordinate (read := label) mw hr x)
  let families := Fintype.piFinset (fun _ : I ↦ u)
  have hrest := Captured.family (s := families)
    (L := fun a ↦ {p : Points (cubic A B) I | p.view ∈ Fiber (G.curve ∘ a)})
    (fun a _ ↦ G.fiber_capture (label := label) (positive := positive) hn hj hr a)
  apply ((Captured.cost hfixed).union hrest).mono
  intro p hp
  by_cases h : ∃ x ∈ s, ∃ i, p.x i = x
  · exact Or.inl h
  have hi (i : I) : ∃ j ∈ u, p.project i ∈ (G.curve j).points := by
    rcases hcov (p.project i) (hp i) with h₁ | h₂ | ht
    · exact (h ⟨_, h₁, none, rfl⟩).elim
    · exact (h ⟨_, h₂, some i, rfl⟩).elim
    · exact ht
  choose a ha hm using hi
  exact Or.inr ⟨a, Fintype.mem_piFinset.mpr ha, hm⟩

end BeyondBox.TwistKummer
