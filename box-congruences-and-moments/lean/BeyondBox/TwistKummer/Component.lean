module

public import BeyondBox.TwistKummer.Lift
public import BeyondBox.TwistKummer.Grid
public import BeyondBox.TwistKummer.Captured

/-!
# Classification of fixed normalized components
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.TwistKummer

variable {E : Type*} [AddCommGroup E] {e : Evaluation E}
  {I : Type*} {D : Type*} {f : ℚ → ℚ} {ρ : ℝ}

/-- The budget on the original points uses a logarithmic x-height. -/
def Within (b : ℝ) (p : Points f I) : Prop := ∀ i, log (naive (p.x i)) ≤ b

def Valid [Fintype I] (e : Evaluation E) (positive : Bool) (p : Points f I) : Prop :=
  Independent e p ∧ (positive = true → 0 < p.d)

abbrev Admissible (e : Evaluation E) (f : ℚ → ℚ) (I : Type*) [Fintype I]
    (positive : Bool) := {C : Cover e f I // C.Eligible positive}

def Uses [Fintype I] {positive : Bool} (c : Admissible e f I positive) (p : Points f I) :=
  c.val.Specializes p

/-- Smooth projective normalization of one component. The parameter type
consists of rational points on the common regular locus. For genus one
the logarithmic height pulled back along the first coordinate is ample. -/
structure Component (f : ℚ → ℚ) (I : Type*) where
  P : Type
  point : P → View f I
  genus : ℕ
  faltings : 1 < genus → Finite P
  mordellWeil : genus = 1 → Nonempty P →
    Nonempty (LatticeCode (fun b p ↦ log (naive (point p).anchor) ≤ b) Set.univ)
  rational : genus = 0 → Nonempty P → ∃ R : Parametrization f I, ∃ s : Finset P,
    ∀ p ∉ s, R.Hits (point p)

namespace Component

variable [Nonempty I] {read : Points f I → D}

def Above (C : Component f I) (s : Set C.P) : Set (Points f I) :=
  {p | ∃ q ∈ s, C.point q = p.view}

theorem transfer (C : Component f I) {s : Set C.P}
    (hs : Sparse id (fun b q ↦ log (naive (C.point q).anchor) ≤ b) ρ s) :
    Sparse read Within ρ (C.Above s) := by
  refine hs.via Points.orientation (fun p q ↦ C.point q = p.view) ?_ ?_
  · rintro b _ p ⟨q, hq, he⟩ hp
    refine ⟨q, hq, ?_, he⟩
    rw [he]
    exact hp none
  · intro p q r hp hq ho
    exact congrArg read (p.eq_of_projects q (congrArg View.face (hp.symm.trans hq)) ho)

variable [Fintype I] {A B : ℤ} {positive : Bool}

theorem capture {label : Points (cubic A B) I → D} (C : Component (cubic A B) I) (hn : NoLine A B)
    (hj : JacobianInput e (cubic A B) I) (hr : 0 < ρ) :
    Captured label Within ρ (Valid e positive)
      (Uses (positive := positive) (e := e)) (C.Above Set.univ) := by
  rcases isEmpty_or_nonempty C.P with h | hp
  · let : IsEmpty C.P := h
    exact Captured.cost (C.transfer (Sparse.finite hr.le Set.finite_univ))
  rcases lt_trichotomy C.genus 1 with hz | he | hh
  · obtain ⟨R, s, hs⟩ := C.rational (by omega) hp
    obtain ⟨M, hm⟩ := R.lift hn hj
    have hx : Sparse label Within ρ (C.Above (s : Set C.P)) :=
      C.transfer (Sparse.finite hr.le s.finite_toSet)
    by_cases h : M.Eligible positive
    · refine ⟨{⟨M, h⟩}, _, hx, ?_⟩
      rintro p ⟨q, _, hq⟩ _
      by_cases hq' : q ∈ s
      · exact Or.inl ⟨q, hq', hq⟩
      · exact Or.inr ⟨⟨M, h⟩, mem_singleton_self _, hm p (hq ▸ hs q hq')⟩
    · refine ⟨∅, _, hx, ?_⟩
      rintro p ⟨q, _, hq⟩ hv
      by_cases hq' : q ∈ s
      · exact Or.inl ⟨q, hq', hq⟩
      · exact (h (M.eligible hv.1 (hm p (hq ▸ hs q hq')) hv.2)).elim
  · obtain ⟨L⟩ := C.mordellWeil he hp
    exact Captured.cost (C.transfer (L.sparse hr))
  · let : Finite C.P := C.faltings hh
    exact Captured.cost (C.transfer (Sparse.finite hr.le Set.finite_univ))

end Component

end BeyondBox.TwistKummer
