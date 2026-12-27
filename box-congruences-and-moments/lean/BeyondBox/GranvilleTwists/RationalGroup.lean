module

public import BeyondBox.GranvilleTwists.Graph
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharZero.Infinite

/-!
# Finiteness by evaluating at three non-roots
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {f : ℤ[X]} {k : ℕ}

/-- A fixed signed twist has only finitely many arguments. This will
follow from the radical estimates, or from Faltings. -/
def FiniteTwists {A : Type*} (F : A → ℤ) : Prop :=
  ∀ d, {x : A | kernel (F x) = d}.Finite

theorem infinite_arguments (hn : f.natDegree ≤ 2*k) (hf : rationalForm f ≠ 0) :
    {q : ℚ | binary f (2*k) (some q) ≠ 0}.Infinite := by
  have he : {q : ℚ | binary f (2*k) (some q) = 0}.Finite := by
    refine (rationalForm f).roots.toFinset.finite_toSet.subset ?_
    intro q hq
    refine Multiset.mem_toFinset.mpr ((mem_roots hf).mpr ?_)
    change binary f (2*k) (some q) = 0 at hq
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hb := binary_eval f hn q
    rw [hq, Int.cast_zero] at hb
    exact (mul_eq_zero.mp hb.symm).resolve_right (pow_ne_zero _ hd)
  exact he.infinite_compl

/-- An alternative to acting on the geometric roots. Three affine
arguments determine a projective transformation and each has only
finitely many possible images. -/
theorem finite_rGroup (hn : f.natDegree ≤ 2*k) (hf : rationalForm f ≠ 0)
    (hfin : FiniteTwists (rValue f (2*k))) : Finite (RGroup f (2*k)) := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := three_points (infinite_arguments hn hf)
  let A := RArg f (2*k)
  let X : A := ⟨some x,hx⟩
  let Y : A := ⟨some y,hy⟩
  let Z : A := ⟨some z,hz⟩
  let U (w : A) := {v : A | kernel (rValue f (2*k) v) = kernel (rValue f (2*k) w)}
  have fin (w : A) : (U w).Finite := hfin _
  let _ : Finite ↥(U X) := (fin X).to_subtype
  let _ : Finite ↥(U Y) := (fin Y).to_subtype
  let _ : Finite ↥(U Z) := (fin Z).to_subtype
  let M := rationalFamily f k hn
  let π (w : A) (g : RGroup f (2*k)) : ↥(U w) :=
    ⟨M.move g w, M.preserve g w⟩
  apply Finite.of_injective (fun g ↦ (π X g, π Y g, π Z g))
  intro g h he
  obtain ⟨m,hm,-⟩ := g.property
  obtain ⟨n,hn,-⟩ := h.property
  have hev (w : A) (e : π w g = π w h) : m.act w.val = n.act w.val := by
    rw [hm,hn]
    exact congrArg (fun t : ↥(U w) ↦ t.val.val) e
  apply Subtype.ext
  rw [← hm,← hn]
  exact m.determined n hxy hxz hyz (hev X (congrArg Prod.fst he))
    (hev Y (congrArg (fun t ↦ t.2.1) he)) (hev Z (congrArg (fun t ↦ t.2.2) he))

end BeyondBox.GranvilleTwists
