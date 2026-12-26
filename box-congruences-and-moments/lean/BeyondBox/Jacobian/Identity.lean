module

public import BeyondBox.Jacobian.Derivations

/-!
# The differential obstruction for a sum of e polynomial values

The statement also covers positive characteristic whenever the indicated
leading coefficients survive differentiation. No separability assertion
is hidden in the matrix argument.
-/

@[expose] public section

noncomputable section

open Finset Polynomial Matrix
open scoped Classical

namespace BeyondBox.Jacobian

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
  {P : F[X]} {f : ι → F[X]} {z : F}

theorem differential (hn : 2 ≤ Fintype.card ι) (hd : P.natDegree = Fintype.card ι)
    (hp : (P.natDegree : F) ≠ 0)
    (D : ι → Derivation ℤ F F) (hc : ∀ j n, D j (P.coeff n) = 0)
    (he : ∀ i j, D j ((f i).eval 0) = if i = j then 1 else 0)
    (h : ∑ i, P.comp (f i) = C z)
    (hs : ∀ i, (f i).natDegree ≠ 0 → ((f i).natDegree : F) ≠ 0) :
    ∀ i, (f i).natDegree = 0 := by
  intro l
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => (f j).natDegree) ⟨l,mem_univ _⟩
  by_contra hl
  let a := (f i).natDegree
  have ha : 0 < a := (Nat.pos_of_ne_zero hl).trans_le (hi l (mem_univ l))
  let A : Matrix ι ι F[X] := Matrix.of fun i j => vary (D j) (f i)
  have hA : A.det ≠ 0 := nonsingular fun i j =>
    (vary_at_zero _ _).trans (he i j)
  have hb (j k) : (A j k).natDegree ≤ a :=
    (degree_vary _ _).trans (hi j (mem_univ j))
  let v (j : ι) := P.derivative.comp (f j)
  have hv : (Fintype.card ι - 1) * a ≤ (v i).natDegree := by
    rw [show v i = P.derivative.comp (f i) by rfl, natDegree_comp,(leading hp).2,hd]
  have hw (k) : (∑ j, v j * A j k).natDegree = 0 := constraint (D k) (hc k) h
  let m (j : ι) := (f j).derivative
  have hm (j : ι) : (m j).natDegree < a := by
    have hj : (f j).natDegree ≤ a := hi j (mem_univ j)
    exact (natDegree_derivative_le _).trans_lt (by omega)
  have hzero := no_motion ha hn hA hb v hv hw m hm (tangent h)
  exact (leading (hs l hl)).1 (congrFun hzero l)

end BeyondBox.Jacobian
