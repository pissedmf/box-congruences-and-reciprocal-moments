module

public import BeyondBox.Smooth.Grid

/-!
# The common closed exceptional locus in the smoothness criterion
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BeyondBox.Smooth
open scoped Classical

namespace BeyondBox.SparseApplications

universe v

variable {σ η : Type*} [Fintype σ] [Fintype η] [DecidableEq σ] [DecidableEq η]
  {L : Type v} [Field L]

/-- Coordinate formulation of dimension at least #η over an algebraically
closed field. It asks for #η coordinates with no algebraic relation. -/
def Spans (η : Type*) {ι : Type*} (V : Set (ι → L)) : Prop :=
  ∃ π : η → ι, ∀ Q : MvPolynomial η L, Q ≠ 0 → ∃ x ∈ V, eval (x ∘ π) Q ≠ 0

def locus (G : σ → MvPolynomial (σ ⊕ η) L) : Set ((σ ⊕ η) → L) :=
  {x | ∀ j, eval x (G j) = 0}

def exceptional (G : σ → MvPolynomial (σ ⊕ η) L)
    (H : (η → σ ⊕ η) → MvPolynomial η L) : Set ((σ ⊕ η) → L) :=
  {x ∈ locus G | ∀ π, eval x (rename π (H π)) = 0}

omit [Fintype σ] [Fintype η] [DecidableEq σ] [DecidableEq η] in
theorem drops {G : σ → MvPolynomial (σ ⊕ η) L}
    {H : (η → σ ⊕ η) → MvPolynomial η L} (hn : ∀ π, H π ≠ 0) :
    ¬Spans η (exceptional G H) := by
  rintro ⟨π,hπ⟩
  obtain ⟨x,hx,h⟩ := hπ _ (hn π)
  apply h
  simpa only [eval_rename] using hx.2 π

omit [Fintype σ] [Fintype η] [DecidableEq σ] [DecidableEq η] in
theorem proper {G : σ → MvPolynomial (σ ⊕ η) L}
    {H : (η → σ ⊕ η) → MvPolynomial η L} (hn : ∀ π, H π ≠ 0)
    (h : Spans η (locus G)) : exceptional G H ⊂ locus G := by
  refine ⟨fun _ hx => hx.1,fun hh => drops (G := G) hn ?_⟩
  exact (Set.Subset.antisymm hh (show exceptional G H ⊆ locus G from
    fun _ hx => hx.1)) ▸ h

omit [Fintype σ] [Fintype η] [DecidableEq σ] [DecidableEq η] in
theorem origin {G : σ → MvPolynomial (σ ⊕ η) L} {k : ℕ} {x}
    (h : Moving G k x) : x ∈ locus G := by
  obtain ⟨f,he,_,hx,_⟩ := h
  have ht : (fun i => (f i).eval 0) = x := funext hx
  rw [← ht]
  intro j
  rw [← Smooth.evaluate,he,Polynomial.eval_zero]

/-- The coefficient bound and the size of the system cutting down
the locus are independent of the field and of all coefficients. -/
theorem smooth (d : σ → ℕ) (η : Type*) [Fintype η] [DecidableEq η] (k : ℕ) :
    ∃ b : ℕ, ∀ (L : Type v) [Field L] [IsAlgClosed L],
      (∀ m : ℕ, 0 < m → m ≤ b → (m : L) ≠ 0) →
      ∀ G : σ → MvPolynomial (σ ⊕ η) L, SmoothData G d →
      ∃ H : (η → σ ⊕ η) → MvPolynomial η L,
        (∀ π, H π ≠ 0 ∧ (rename π (H π)).totalDegree ≤ b) ∧
        (∀ x, Moving G k x → x ∈ exceptional G H) ∧
        ¬Spans η (exceptional G H) ∧
        (Spans η (locus G) → exceptional G H ⊂ locus G) := by
  choose c hc using fun π : η → σ ⊕ η => Smooth.exceptional.{v} d π k
  let b := univ.sup c
  refine ⟨b,fun L _ _ hL G hG => ?_⟩
  have hb (π) : c π ≤ b := le_sup (f := c) (mem_univ _)
  choose H hn hd hz using fun π =>
    hc π L (fun m hm h => hL m hm (h.trans (hb π))) G hG
  refine ⟨H,fun π => ⟨hn π,(totalDegree_rename_le _ _).trans
    ((hd π).trans (hb π))⟩,?_,drops hn,proper hn⟩
  intro x hx
  refine ⟨origin hx,fun π => ?_⟩
  rw [eval_rename]
  exact hz π x hx

end BeyondBox.SparseApplications
