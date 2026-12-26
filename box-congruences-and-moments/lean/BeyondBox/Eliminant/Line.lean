module

public import BeyondBox.Eliminant.Movable

/-!
# A zero-free interpolation eliminates the nonlinear terms
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BeyondBox.Taylor
open scoped Classical

namespace BeyondBox.Eliminant

variable {F E : Type} [Field F] [Field E] {m J N : ℕ}

variable [CharZero E] [IsAlgClosed E]
variable (f : Fin 2 → E[X]) {v : E[X]}

omit [CharZero E] in
theorem constant {p : E[X]} (h : ∀ t, p.eval t ≠ 0) : p.eval 1 = p.eval 0 := by
  have hd : p.degree = 0 := by
    by_contra hn
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p hn
    exact h x hx
  have he : p.natDegree = 0 := by
    rw [natDegree,hd]
    rfl
  rw [eq_C_of_natDegree_eq_zero he,eval_C,eval_C]

def line (v : E[X]) (t : E) :=
  C (v.coeff 1) * X + C t * (v - C (v.coeff 1) * X)

def universalLine (v : E[X]) : (E[X])[X] :=
  let A : (E[X])[X] := C (C (v.coeff 1)) * X
  A + C X * (v.map C - A)

omit [CharZero E] [IsAlgClosed E] in
theorem at_point (v : E[X]) (t : E) :
    (universalLine v).map (evalRingHom t) = line v t := by
  have he : (evalRingHom t).comp C = RingHom.id E :=
    RingHom.ext fun _ => eval_C
  simp only [universalLine,line,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    map_C,map_X,Polynomial.map_map,he,Polynomial.map_id]
  change C ((C _).eval t) * X + C (X.eval t) * (_ - C ((C _).eval t) * X) = _
  rw [eval_C,eval_X]

omit [IsAlgClosed E] in
theorem along (P : MvPolynomial (Params J) ℚ) (v : E[X]) :
    ∃ p : E[X], ∀ t, p.eval t = value P (readPair J (compose f (line v t))) := by
  let x : Params J → E[X] := fun j =>
    (((f j.1).map C).comp (universalLine v)).coeff j.2.val
  refine ⟨MvPolynomial.eval₂Hom (C.comp (Rat.castHom E)) x P,?_⟩
  intro t
  change evalRingHom t _ = _
  rw [MvPolynomial.map_eval₂Hom,value]
  refine MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) ?_ rfl
  funext j
  have he : (evalRingHom t).comp C = RingHom.id E :=
    RingHom.ext fun _ => eval_C
  dsimp only [x]
  rw [← coeff_map,map_comp,at_point,Polynomial.map_map,he,Polynomial.map_id]
  rfl

theorem unchanged (P : MvPolynomial (Params J) ℚ)
    (h : ∀ u : E[X], u.eval 0 = 0 → u.coeff 1 ≠ 0 →
      value P (readPair J (compose f u)) ≠ 0)
    (hv : v.eval 0 = 0) (ha : v.coeff 1 ≠ 0) :
    value P (readPair J (compose f v)) =
      value P (readPair J (compose f (C (v.coeff 1) * X))) := by
  obtain ⟨p,hp⟩ := along f P v
  have hn : ∀ t, p.eval t ≠ 0 := by
    intro t
    rw [hp]
    apply h
    · simp [line,hv]
    simp [line,coeff_C_mul,ha]
  have he := constant hn
  rw [hp,hp] at he
  simpa [line] using he

end BeyondBox.Eliminant
